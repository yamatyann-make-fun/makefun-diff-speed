'use strict';
// makefun-diff-speed's driver (main.ts runs main()): the WebAssembly mode.
//
// The same steps as the raw-bytes mode, run by the kernels of k.cjs compiled by w.cjs (ahead of time, into b.cjs): the input is read straight
// into the module's memory, the JSON is walked here, and each case's patch is written by the kernels into the output
// region, which is then written out as it stands. A case with a non-canonical escape takes the string mode (d.cjs,
// loaded only then).

const { MORE, QUOTE, use, shift, stringEnd, edge, skipWs, walkObject } = require('./j.cjs');

let buf;

function main() {
  const fs = require('node:fs');
  // The kernels' bytes, generated from k.cjs by w.cjs (node gen.cjs builds b.cjs).
  const { H, B } = require('./b.cjs');
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const PAGE = 65536;
  const CHUNK = 1 << 17;
  const BEAM = 24;
  const align = (v) => (v + 7) & ~7;
  const fd = fs.openSync(inDir + '/cases.json', 'r');
  const size = fs.fstatSync(fd).size;
  // Memory: the header, the input window (read a chunk at a time, slid back to its start as cases are done, so only
  // about one case's bytes are ever resident), one answer's output, then the work arrays. Pages are only made
  // resident when first touched, so each region is sized for the worst case and costs only what it uses.
  const IN = 4096;
  // The answers go after the window's bytes; their room ends at WORK (a patch that might not fit there takes the
  // string mode). The memory is kept small: V8 counts it as external memory, and a large one sets off collections.
  const OUT = align(IN + size + CHUNK + 16);
  const WORK = align(OUT + Math.min(size, 6 << 20) + 65536);
  const mem = new WebAssembly.Memory({ initial: Math.ceil(WORK / PAGE) + 1 });
  const kernels = new WebAssembly.Instance(new WebAssembly.Module(Buffer.from(B, 'base64')), { e: { m: mem } }).exports;
  let i32 = new Int32Array(mem.buffer, 0, 1024);
  let winLen = 0; // valid bytes at IN
  let fileOff = 0; // the file offset of the byte at IN + winLen
  const view = () => {
    buf = Buffer.from(mem.buffer, 0, IN + winLen);
    use(buf);
  };
  let hint = CHUNK; // how much to read when a case runs out: the last case's size, else a chunk
  const readMore = () => {
    if (fileOff >= size) return false;
    const want = Math.min(Math.max(CHUNK, hint), size - fileOff);
    hint = CHUNK;
    const into = new Uint8Array(mem.buffer, IN + winLen, want);
    let got = 0;
    while (got < want) {
      const r = fs.readSync(fd, into, got, want - got, fileOff + got);
      if (r <= 0) throw new Error('short read');
      got += r;
    }
    winLen += want;
    fileOff += want;
    view();
    return true;
  };
  /** Moves the bytes from p on to the window's start; returns p's new place. */
  const slide = (p) => {
    const keep = IN + winLen - p;
    if (p > IN && keep > 0) new Uint8Array(mem.buffer).copyWithin(IN, p, p + keep);
    shift(p - IN);
    winLen = keep;
    view();
    return IN;
  };
  /** f(p) at p, reading more of the input (and sliding the window back to p) until it no longer runs out. */
  const parse = (p, f) => {
    for (;;) {
      try {
        return { p, end: f(p) };
      } catch (err) {
        if (err !== MORE) throw err;
        p = slide(p);
        if (!readMore()) throw new Error('cases.json ends early');
      }
    }
  };

  let capL = 0;
  let trCap = 1 << 20;
  let tabSize = 0;
  let shared = 0; // where the cut's and the bound's rooms begin
  /** Packs the bound's and the search's arrays tightly from the shared room's start, for n old and m new lines. */
  const pack = (n, m, ids) => {
    let a = shared;
    const take = (slot, count) => {
      i32[slot >> 2] = a;
      a = align(a + 4 * count);
    };
    for (const s of [H.CA, H.CB, H.PB]) take(s, ids + 2);
    for (const s of [H.XA, H.SPI, H.SMI]) take(s, n + 4);
    for (const s of [H.XB, H.SPJ, H.SMJ, H.F1, H.F2]) take(s, m + 4);
    take(H.FS, n + m + 8);
  };
  const layout = (lines) => {
    // Room for a power of two lines, so that cases of about one size share one layout (and its pages).
    capL = 1 << 12;
    while (capL < lines) capL *= 2;
    capL = Math.min(capL, (1 << 21) - 16);
    // The table holds at most half its slots in use (CAPI); more ids than that is a retry with more room.
    tabSize = 1 << 12;
    while (tabSize < capL) tabSize *= 2;
    let a = WORK;
    const perLine = 4 + 3 + 3 + 4 + 13 + 1; // the lines, steps, script and changes, the shared room, slack
    const top = a + 4 * tabSize + 4 * perLine * (capL + 8) + 4 * trCap + 65536;
    if (top > mem.buffer.byteLength) mem.grow(Math.ceil((top - mem.buffer.byteLength) / PAGE));
    i32 = new Int32Array(mem.buffer, 0, 1024);
    view();
    const take = (slot, count) => {
      i32[slot >> 2] = a;
      a = align(a + 4 * count);
    };
    i32[H.MASK >> 2] = tabSize - 1;
    i32[H.CAPL >> 2] = capL;
    i32[H.CAPI >> 2] = tabSize >> 1;
    i32[H.TRCAP >> 2] = trCap;
    // The lines (live until the patch is written), then the steps and the script.
    for (const s of [H.LS, H.ID]) take(s, capL + 2);
    for (const s of [H.LO, H.HI, H.AT]) take(s, capL + 8);
    take(H.SEG, 3 * (capL + 4));
    take(H.CH, 4 * (capL + 4));
    // The hash table and the ids' records live only while the lines are cut (the table is cleared for each case);
    // the bound's and the search's arrays come after the cut, so they share the same room (fewer pages touched).
    shared = a;
    take(H.TAB, tabSize);
    for (const s of [H.IH, H.IST, H.ILN, H.ILI]) take(s, (tabSize >> 1) + 2);
    const cutEnd = a;
    a = shared;
    for (const s of [H.CA, H.CB, H.PB]) take(s, capL + 2);
    for (const s of [H.XA, H.XB, H.SPI, H.SMI, H.SPJ, H.SMJ, H.F1, H.F2]) take(s, capL + 4);
    take(H.FS, 2 * capL + 8);
    if (a < cutEnd) a = cutEnd;
    // The trace last: it alone grows (layout again with the same lines), and nothing before it moves.
    take(H.TR, trCap);
  };
  layout(4096);

  const ofd = fs.openSync(outDir + '/answers.json', 'w');
  readMore();
  let p = parse(IN, (q) => edge(skipWs(q))).end;
  if (buf[p] !== 0x5b) throw new Error('array expected');
  p = parse(p + 1, (q) => edge(skipWs(q))).end;
  let lead = 0x5b; // the byte written before the next answer: [ then ,
  let any = false;
  while (buf[p] !== 0x5d) {
    // One case, {"id": ..., "input": {...}}, wholly in the window.
    const c = { p: 0, after: 0, os: -1, oe: -1, ns: -1, ne: -1 };
    const r = parse(p, (q) =>
      walkObject(q, (key, v) => {
        if (key !== 'input') return -1;
        c.p = v;
        c.os = -1;
        c.ns = -1;
        c.after = walkObject(v, (k2, v2) => {
          if ((k2 !== 'old' && k2 !== 'new') || buf[v2] !== QUOTE) return -1;
          const e = stringEnd(v2 + 1);
          if (k2 === 'old') {
            c.os = v2 + 1;
            c.oe = e;
          } else {
            c.ns = v2 + 1;
            c.ne = e;
          }
          return e + 1;
        });
        return c.after;
      }),
    );
    const caseEnd = r.end;
    hint = caseEnd - r.p; // the next case is likely about as long
    // The answer is written just past the window's bytes (pages the window uses anyway), and out before more input
    // is read; the room up to WORK holds any answer (at most four bytes per input byte).
    const op0 = align(IN + winLen + 64);
    let op = op0;
    const mb = Buffer.from(mem.buffer);
    mb[op++] = lead;
    lead = 0x2c;
    let ok = c.os >= 0 && c.ns >= 0;
    // A first guess at the lines (escaped lines here run about 40 bytes); too few only costs a retry.
    let guess = ((c.oe - c.os + c.ne - c.ns) / 24 + 1024) | 0;
    while (ok) {
      if (guess > capL) layout(guess);
      // Fresh line ids for this case: nothing carries over from the case before (the table shares its room with
      // the last case's bound, so it is cleared).
      new Int32Array(mem.buffer, i32[H.TAB >> 2], tabSize).fill(0);
      i32[H.GEN >> 2] = 1;
      i32[H.NLINES >> 2] = 0;
      i32[H.NIDS >> 2] = 0;
      let rc = kernels.cut(c.os, c.oe, -1);
      const n = i32[H.NLINES >> 2];
      if (rc === 1) rc = kernels.cut(c.ns, c.ne, n);
      if (rc === -1) {
        if (capL >= (1 << 21) - 16) {
          ok = false; // more lines than the table's stamps can number: the string mode takes it
          break;
        }
        guess = Math.min(2 * capL, ((c.oe - c.os + c.ne - c.ns) >> 1) + 8);
        continue;
      }
      if (rc === 0) {
        ok = false;
        break;
      }
      const m = i32[H.NLINES >> 2] - n;
      pack(n, m, i32[H.NIDS >> 2]);
      const h0 = kernels.prep(n, m);
      let D = -1;
      if (h0 >= 0) {
        const most = i32[H.NN >> 2] + i32[H.MM >> 2];
        // A u16 trace (half the pages) when every old position fits.
        const narrow = i32[H.NN >> 2] < 0xffff;
        i32[H.NARROW >> 2] = narrow ? 1 : 0;
        const searchBeam = narrow ? kernels.searchBeam16 : kernels.searchBeam;
        const search = narrow ? kernels.search16 : kernels.search;
        // U from the beam's script (an upper bound on D, most often D itself).
        let U = -2;
        while (U === -2) {
          U = searchBeam(BEAM);
          if (U === -2) {
            trCap *= 2;
            layout(capL);
          }
        }
        if (U < 0 || U > most) U = most;
        for (;;) {
          D = search(U);
          if (D >= 0) break;
          if (D === -2) {
            trCap *= 2;
            layout(capL);
            continue;
          }
          if (U >= most) throw new Error('makefun-diff-speed: the search found no script');
          U = U + (U >> 3) + 16;
          if (U > most) U = most;
        }
      }
      const nseg = kernels.back(D);
      const end = kernels.patch(n, m, nseg, op, WORK - op);
      if (end < 0) ok = false;
      else op = end;
      break;
    }
    let answer = null;
    if (!ok) {
      const { diffPatchString } = require('./d.cjs');
      answer = JSON.stringify(diffPatchString(JSON.parse(buf.toString('utf8', c.p, c.after))));
    }
    any = true;
    fs.writeSync(ofd, Buffer.from(mem.buffer), op0, op - op0);
    if (answer !== null) fs.writeSync(ofd, answer);
    p = parse(caseEnd, (q) => {
      q = edge(skipWs(q));
      if (buf[q] === 0x2c) q = edge(skipWs(q + 1));
      return q;
    }).end;
  }
  fs.writeSync(ofd, any ? ']' : '[]');
  fs.closeSync(ofd);
  fs.closeSync(fd);
}

module.exports = { main };
