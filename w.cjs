'use strict';
// A tiny compiler from JS arrays to a WebAssembly module (all values i32, one imported memory e.m).
//
// A function is { name, params: [names], locals: [names], result: bool, body: [statements], export: bool }.
// Statements:
//   ['set', x, e]                     x = e
//   ['store', addr, e, off?]          i32 at addr + off (also 'store8', 'store16')
//   ['if', c, [then], [else]?]
//   ['while', c, [body]]              'continue' re-tests c
//   ['for', [init], c, [step], [body]] 'continue' runs step
//   ['loop', [body]]                  until 'break' or 'return'
//   ['break'], ['continue'], ['return', e?]
//   ['fill', addr, byte, n], ['copy', dst, src, n]   (bulk memory)
//   ['call', f, ...args]              (a result is dropped)
// Expressions: a number (i32 constant), a name (local), ['load', addr, off?] (also 'load8' unsigned, 'load16'
// unsigned), ['call', f, ...args], ['tee', x, e], ['?', c, a, b] (select: both evaluated), ['&&', a, b], ['||', a, b]
// (short-circuit, 0 or the right side), ['!', e] (eqz), ['memsize'], ['memgrow', pages], and the binary operators
// + - * & | ^ << >> >>> == != < <= > >= (signed) <u <=u >u >=u /u %u.
//
// 64-bit: locals named in locals64 are i64; ['c64', bigint], ['load64', addr, off?], ['wrap', e] (i32 of an i64),
// ['ext', e] (an i32 zero-extended), and the i64 operators +64 -64 *64 &64 |64 ^64 <<64 >>>64 ==64 !=64 (the
// comparisons give an i32), ['eqz64', e], ['ctz64', e].
//
// SIMD: locals named in locals128 are v128; ['v128load', addr, off?], ['splat8', e] (i8x16 of an i32's low byte),
// ['eq8', a, b] (i8x16 lanes equal), ['bitmask8', v] (an i32 of the lanes' top bits); and ['ctz', e] for an i32.

const BIN = {
  '+': 0x6a, '-': 0x6b, '*': 0x6c, '/u': 0x6e, '%u': 0x70, '&': 0x71, '|': 0x72, '^': 0x73, '<<': 0x74, '>>': 0x75,
  '>>>': 0x76, '==': 0x46, '!=': 0x47, '<': 0x48, '<u': 0x49, '>': 0x4a, '>u': 0x4b, '<=': 0x4c, '<=u': 0x4d,
  '>=': 0x4e, '>=u': 0x4f,
  '+64': 0x7c, '-64': 0x7d, '*64': 0x7e, '&64': 0x83, '|64': 0x84, '^64': 0x85, '<<64': 0x86, '>>>64': 0x88,
  '==64': 0x51, '!=64': 0x52,
};

function uleb(out, v) {
  do {
    let b = v & 0x7f;
    v >>>= 7;
    if (v !== 0) b |= 0x80;
    out.push(b);
  } while (v !== 0);
}

function sleb(out, v) {
  v |= 0;
  for (;;) {
    const b = v & 0x7f;
    v >>= 7;
    if ((v === 0 && (b & 0x40) === 0) || (v === -1 && (b & 0x40) !== 0)) {
      out.push(b);
      return;
    }
    out.push(b | 0x80);
  }
}

function sleb64(out, v) {
  v = BigInt.asIntN(64, v);
  for (;;) {
    const b = Number(v & 0x7fn);
    v >>= 7n;
    if ((v === 0n && (b & 0x40) === 0) || (v === -1n && (b & 0x40) !== 0)) {
      out.push(b);
      return;
    }
    out.push(b | 0x80);
  }
}

function str(out, s) {
  uleb(out, s.length);
  for (let i = 0; i < s.length; i++) out.push(s.charCodeAt(i));
}

function section(out, id, body) {
  out.push(id);
  uleb(out, body.length);
  for (const b of body) out.push(b);
}

function compileFunction(f, index) {
  const names = new Map();
  for (const p of f.params) names.set(p, names.size);
  for (const l of [...(f.locals || []), ...(f.locals64 || []), ...(f.locals128 || [])]) {
    if (names.has(l)) throw new Error(`${f.name}: ${l} declared twice`);
    names.set(l, names.size);
  }
  const code = [];
  const labels = []; // 'brk', 'cont', 'if', 'blk'
  const local = (x) => {
    const i = names.get(x);
    if (i === undefined) throw new Error(`${f.name}: unknown local ${x}`);
    return i;
  };
  const depthOf = (kind) => {
    for (let i = labels.length - 1; i >= 0; i--) if (labels[i] === kind) return labels.length - 1 - i;
    throw new Error(`${f.name}: ${kind} outside a loop`);
  };
  const memarg = (align, off) => {
    uleb(code, align);
    uleb(code, off || 0);
  };
  function expr(e) {
    if (typeof e === 'number') {
      code.push(0x41);
      sleb(code, e);
      return;
    }
    if (typeof e === 'string') {
      code.push(0x20);
      uleb(code, local(e));
      return;
    }
    const op = e[0];
    if (op in BIN) {
      expr(e[1]);
      expr(e[2]);
      code.push(BIN[op]);
      return;
    }
    switch (op) {
      case 'load':
        expr(e[1]);
        code.push(0x28);
        memarg(2, e[2]);
        return;
      case 'load8':
        expr(e[1]);
        code.push(0x2d);
        memarg(0, e[2]);
        return;
      case 'load16':
        expr(e[1]);
        code.push(0x2f);
        memarg(1, e[2]);
        return;
      case 'call': {
        const g = index.get(e[1]);
        if (g === undefined) throw new Error(`${f.name}: unknown function ${e[1]}`);
        for (let i = 2; i < e.length; i++) expr(e[i]);
        code.push(0x10);
        uleb(code, g.i);
        if (!g.f.result) throw new Error(`${f.name}: ${e[1]} has no result`);
        return;
      }
      case 'tee':
        expr(e[2]);
        code.push(0x22);
        uleb(code, local(e[1]));
        return;
      case '?':
        expr(e[2]);
        expr(e[3]);
        expr(e[1]);
        code.push(0x1b);
        return;
      case '&&':
        expr(e[1]);
        code.push(0x04, 0x7f);
        labels.push('if');
        expr(e[2]);
        code.push(0x05);
        code.push(0x41, 0);
        code.push(0x0b);
        labels.pop();
        return;
      case '||':
        expr(e[1]);
        code.push(0x04, 0x7f);
        labels.push('if');
        code.push(0x41, 1);
        code.push(0x05);
        expr(e[2]);
        code.push(0x0b);
        labels.pop();
        return;
      case '!':
        expr(e[1]);
        code.push(0x45);
        return;
      case 'v128load':
        expr(e[1]);
        code.push(0xfd, 0x00);
        memarg(0, e[2]);
        return;
      case 'splat8':
        expr(e[1]);
        code.push(0xfd, 0x0f);
        return;
      case 'eq8':
        expr(e[1]);
        expr(e[2]);
        code.push(0xfd, 0x23);
        return;
      case 'bitmask8':
        expr(e[1]);
        code.push(0xfd, 0x64);
        return;
      case 'ctz':
        expr(e[1]);
        code.push(0x68);
        return;
      case 'c64':
        code.push(0x42);
        sleb64(code, e[1]);
        return;
      case 'load64':
        expr(e[1]);
        code.push(0x29);
        memarg(3, e[2]);
        return;
      case 'wrap':
        expr(e[1]);
        code.push(0xa7);
        return;
      case 'ext':
        expr(e[1]);
        code.push(0xad);
        return;
      case 'eqz64':
        expr(e[1]);
        code.push(0x50);
        return;
      case 'ctz64':
        expr(e[1]);
        code.push(0x7a);
        return;
      case 'memsize':
        code.push(0x3f, 0x00);
        return;
      case 'memgrow':
        expr(e[1]);
        code.push(0x40, 0x00);
        return;
      default:
        throw new Error(`${f.name}: unknown expression ${op}`);
    }
  }
  function stmts(list) {
    for (const s of list) stmt(s);
  }
  function stmt(s) {
    const op = s[0];
    switch (op) {
      case 'set':
        expr(s[2]);
        code.push(0x21);
        uleb(code, local(s[1]));
        return;
      case 'store':
      case 'store8':
      case 'store16':
        expr(s[1]);
        expr(s[2]);
        code.push(op === 'store' ? 0x36 : op === 'store8' ? 0x3a : 0x3b);
        memarg(op === 'store' ? 2 : op === 'store8' ? 0 : 1, s[3]);
        return;
      case 'if':
        expr(s[1]);
        code.push(0x04, 0x40);
        labels.push('if');
        stmts(s[2]);
        if (s[3] && s[3].length > 0) {
          code.push(0x05);
          stmts(s[3]);
        }
        code.push(0x0b);
        labels.pop();
        return;
      case 'while':
        code.push(0x02, 0x40);
        labels.push('brk');
        code.push(0x03, 0x40);
        labels.push('cont');
        expr(s[1]);
        code.push(0x45, 0x0d);
        uleb(code, 1);
        stmts(s[2]);
        code.push(0x0c, 0x00);
        code.push(0x0b);
        labels.pop();
        code.push(0x0b);
        labels.pop();
        return;
      case 'for':
        stmts(s[1]);
        code.push(0x02, 0x40);
        labels.push('brk');
        code.push(0x03, 0x40);
        labels.push('top');
        expr(s[2]);
        code.push(0x45, 0x0d);
        uleb(code, 1);
        code.push(0x02, 0x40);
        labels.push('cont');
        stmts(s[4]);
        code.push(0x0b);
        labels.pop();
        stmts(s[3]);
        code.push(0x0c, 0x00);
        code.push(0x0b);
        labels.pop();
        code.push(0x0b);
        labels.pop();
        return;
      case 'loop':
        code.push(0x02, 0x40);
        labels.push('brk');
        code.push(0x03, 0x40);
        labels.push('cont');
        stmts(s[1]);
        code.push(0x0c, 0x00);
        code.push(0x0b);
        labels.pop();
        code.push(0x0b);
        labels.pop();
        return;
      case 'break':
        code.push(0x0c);
        uleb(code, depthOf('brk'));
        return;
      case 'continue':
        code.push(0x0c);
        uleb(code, depthOf('cont'));
        return;
      case 'return':
        if (s.length > 1) expr(s[1]);
        code.push(0x0f);
        return;
      case 'fill':
        expr(s[1]);
        expr(s[2]);
        expr(s[3]);
        code.push(0xfc, 0x0b, 0x00);
        return;
      case 'copy':
        expr(s[1]);
        expr(s[2]);
        expr(s[3]);
        code.push(0xfc, 0x0a, 0x00, 0x00);
        return;
      case 'call': {
        const g = index.get(s[1]);
        if (g === undefined) throw new Error(`${f.name}: unknown function ${s[1]}`);
        for (let i = 2; i < s.length; i++) expr(s[i]);
        code.push(0x10);
        uleb(code, g.i);
        if (g.f.result) code.push(0x1a);
        return;
      }
      default:
        throw new Error(`${f.name}: unknown statement ${op}`);
    }
  }
  stmts(f.body);
  if (f.result) code.push(0x00); // unreachable: a function with a result ends in a return
  code.push(0x0b);
  const body = [];
  const nLocals = (f.locals || []).length;
  const nLocals64 = (f.locals64 || []).length;
  const nLocals128 = (f.locals128 || []).length;
  uleb(body, (nLocals > 0 ? 1 : 0) + (nLocals64 > 0 ? 1 : 0) + (nLocals128 > 0 ? 1 : 0));
  if (nLocals > 0) {
    uleb(body, nLocals);
    body.push(0x7f);
  }
  if (nLocals64 > 0) {
    uleb(body, nLocals64);
    body.push(0x7e);
  }
  if (nLocals128 > 0) {
    uleb(body, nLocals128);
    body.push(0x7b);
  }
  for (const b of code) body.push(b);
  return body;
}

/** The module's bytes, importing its memory as e.m (at least minPages pages). */
function compile(funcs, minPages) {
  const index = new Map();
  funcs.forEach((f, i) => index.set(f.name, { i, f }));
  // One type per (params, result) shape.
  const types = [];
  const typeOf = funcs.map((f) => {
    const key = `${f.params.length}:${f.result ? 1 : 0}`;
    let t = types.indexOf(key);
    if (t < 0) {
      types.push(key);
      t = types.length - 1;
    }
    return t;
  });
  const out = [0x00, 0x61, 0x73, 0x6d, 0x01, 0x00, 0x00, 0x00];
  const typeSec = [];
  uleb(typeSec, types.length);
  for (const key of types) {
    const [np, nr] = key.split(':').map(Number);
    typeSec.push(0x60);
    uleb(typeSec, np);
    for (let i = 0; i < np; i++) typeSec.push(0x7f);
    uleb(typeSec, nr);
    for (let i = 0; i < nr; i++) typeSec.push(0x7f);
  }
  section(out, 1, typeSec);
  const importSec = [];
  uleb(importSec, 1);
  str(importSec, 'e');
  str(importSec, 'm');
  importSec.push(0x02, 0x00);
  uleb(importSec, minPages);
  section(out, 2, importSec);
  const funcSec = [];
  uleb(funcSec, funcs.length);
  for (const t of typeOf) uleb(funcSec, t);
  section(out, 3, funcSec);
  const exportSec = [];
  const exported = funcs.filter((f) => f.export);
  uleb(exportSec, exported.length);
  for (const f of exported) {
    str(exportSec, f.name);
    exportSec.push(0x00);
    uleb(exportSec, index.get(f.name).i);
  }
  section(out, 7, exportSec);
  const codeSec = [];
  uleb(codeSec, funcs.length);
  for (const f of funcs) {
    const body = compileFunction(f, index);
    uleb(codeSec, body.length);
    for (const b of body) codeSec.push(b);
  }
  section(out, 10, codeSec);
  return Uint8Array.from(out);
}

module.exports = { compile };
