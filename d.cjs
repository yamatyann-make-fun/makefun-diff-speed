'use strict';
// makefun-diff-speed: an exact, faster drop-in for makefun-diff 1.0.0.
//
// The answer only depends on which (old line, new line) pairs the edit script keeps, so the work is:
//   1. intern every line to an integer id (equal ids <=> equal lines, newline or its absence included);
//   2. strip the common prefix, then the common suffix of what is left;
//   3. run Myers's greedy forward search on the ids with make.fun's tie-break (deletion when both reach one point),
//      keeping only the furthest x per diagonal per step in a flat Int32Array trace, then backtrack;
//   4. write the makefun-diff/1 patch.
//
// Step 3 prunes points that provably cannot lie on the first path to reach both ends. LB(x, y) is a lower bound on
// the edits any path needs from (x, y) to the end: every remaining line that never occurs in the other text's middle
// must be deleted or inserted, and the remaining lines that do occur must still balance. LB is consistent (one edit
// changes it by at most 1, a kept pair changes it by 0), so with any U >= D (D the true edit count) every point on the
// true search's path to the end has d + LB <= D <= U. Dropping the other points only lowers values that are not on
// that path, which never changes a choice made on the path (the kept candidate is unchanged and the other is only
// lower), so the path found at step D is the reference's. If a guessed U is below D the pruned search dies out before
// reaching the end (it can never reach it earlier than D), and we retry with a larger U.

const CONTEXT = 3;

// ------------------------------------------------------------------------------------------------ Myers search

let trace = new Int32Array(1 << 22);

function growTrace(need) {
  let size = trace.length;
  while (size < need) size *= 2;
  const t = new Int32Array(size);
  t.set(trace);
  trace = t;
}

/**
 * The kept segments of the edit script of A[a0, a0+n) into B[b0, b0+m), as triples (old start, new start, length)
 * in absolute indices, pushed onto `out` in order.
 */
function diffMiddle(A, a0, n, B, b0, m, nIds, out) {
  if (n === 0 || m === 0) return;
  // Unique-line counts from each position to the end (lines whose id never occurs in the other side's middle).
  const cntA = new Int32Array(nIds);
  const cntB = new Int32Array(nIds);
  for (let i = 0; i < n; i++) cntA[A[a0 + i]]++;
  for (let j = 0; j < m; j++) cntB[B[b0 + j]]++;
  const uA = new Int32Array(n + 1);
  const uB = new Int32Array(m + 1);
  for (let i = n - 1; i >= 0; i--) uA[i] = uA[i + 1] + (cntB[A[a0 + i]] === 0 ? 1 : 0);
  for (let j = m - 1; j >= 0; j--) uB[j] = uB[j + 1] + (cntA[B[b0 + j]] === 0 ? 1 : 0);

  const lb0 = lowerBound(uA, uB, n, m, 0, 0);
  // First guess from the practice and generated sets (D is about 1.7 LB0 there); a low guess only costs a retry.
  let U = Math.ceil(lb0 * 1.8) + 16;
  for (;;) {
    const D = search(A, a0, n, B, b0, m, uA, uB, U);
    if (D >= 0) {
      backtrack(A, a0, n, B, b0, m, D, out);
      return;
    }
    U = U + (U >> 2) + 16;
  }
}

function lowerBound(uA, uB, n, m, x, y) {
  const ua = uA[x];
  const ub = uB[y];
  const bal = n - x - ua - (m - y - ub);
  return ua + ub + (bal < 0 ? -bal : bal);
}

// Per step d: the first diagonal stored, the last, and where its values start in `trace`.
let stepLo = new Int32Array(1 << 16);
let stepHi = new Int32Array(1 << 16);
let stepAt = new Int32Array(1 << 16);

function growSteps(need) {
  let size = stepLo.length;
  while (size < need) size *= 2;
  const lo = new Int32Array(size);
  const hi = new Int32Array(size);
  const at = new Int32Array(size);
  lo.set(stepLo);
  hi.set(stepHi);
  at.set(stepAt);
  stepLo = lo;
  stepHi = hi;
  stepAt = at;
}

/** The pruned greedy search with bound U; returns the step at which it reaches (n, m), or -1 if it dies out. */
function search(A, a0, n, B, b0, m, uA, uB, U) {
  const delta = n - m;
  // d = 0: diagonal 0, the snake from (0, 0).
  let x = 0;
  while (x < n && x < m && A[a0 + x] === B[b0 + x]) x++;
  if (x >= n && x >= m) {
    stepLo[0] = 0;
    stepHi[0] = 0;
    stepAt[0] = 0;
    trace[0] = x;
    return 0;
  }
  stepLo[0] = 0;
  stepHi[0] = 0;
  stepAt[0] = 0;
  trace[0] = x;
  let top = 1;
  for (let d = 1; d <= U; d++) {
    if (d >= stepLo.length) growSteps(d + 1);
    const pLo = stepLo[d - 1];
    const pHi = stepHi[d - 1];
    const pAt = stepAt[d - 1];
    if (pHi < pLo) return -1;
    let kLo = pLo - 1;
    let kHi = pHi + 1;
    if (kLo < -m) kLo = kLo + 2 * Math.ceil((-m - kLo) / 2);
    if (kHi > n) kHi = kHi - 2 * Math.ceil((kHi - n) / 2);
    const width = ((kHi - kLo) >> 1) + 1;
    if (top + width > trace.length) growTrace(top + width);
    const at = top;
    let first = 0x7fffffff;
    let last = -0x7fffffff;
    const slack = U - d;
    for (let k = kLo, idx = at; k <= kHi; k += 2, idx++) {
      // Candidates from step d - 1: diagonal k - 1 (deletion) and k + 1 (insertion).
      let xDel = -1;
      if (k - 1 >= pLo && k - 1 <= pHi) {
        const v = trace[pAt + ((k - 1 - pLo) >> 1)];
        if (v >= 0 && v < n) xDel = v + 1;
      }
      let xIns = -1;
      if (k + 1 >= pLo && k + 1 <= pHi) {
        const v = trace[pAt + ((k + 1 - pLo) >> 1)];
        if (v >= 0 && v - k - 1 < m) xIns = v;
      }
      let xx = xDel >= xIns ? xDel : xIns;
      if (xx < 0) {
        trace[idx] = -1;
        continue;
      }
      let yy = xx - k;
      while (xx < n && yy < m && A[a0 + xx] === B[b0 + yy]) {
        xx++;
        yy++;
      }
      if (xx >= n && yy >= m) {
        trace[idx] = xx;
        stepLo[d] = kLo;
        stepHi[d] = kHi;
        stepAt[d] = at;
        return d;
      }
      // Prune: a point whose bound already exceeds U lies on no path that reaches the end within U edits.
      const ua = uA[xx];
      const ub = uB[yy];
      const bal = n - xx - ua - (m - yy - ub);
      if (ua + ub + (bal < 0 ? -bal : bal) > slack) {
        trace[idx] = -1;
        continue;
      }
      trace[idx] = xx;
      if (k < first) first = k;
      last = k;
    }
    // Keep only the live span (dead ends trimmed) to bound the next step's range.
    if (last < first) {
      stepLo[d] = 1;
      stepHi[d] = 0;
      stepAt[d] = at;
      return -1;
    }
    const skip = (first - kLo) >> 1;
    if (skip > 0) trace.copyWithin(at, at + skip, at + skip + ((last - first) >> 1) + 1);
    stepLo[d] = first;
    stepHi[d] = last;
    stepAt[d] = at;
    top = at + ((last - first) >> 1) + 1;
    void delta;
  }
  return -1;
}

function valueAt(d, k) {
  const lo = stepLo[d];
  const hi = stepHi[d];
  if (k < lo || k > hi) return -1;
  return trace[stepAt[d] + ((k - lo) >> 1)];
}

/** Walks the trace back from (n, m) at step D and pushes the kept segments in order. */
function backtrack(A, a0, n, B, b0, m, D, out) {
  const segs = [];
  let k = n - m;
  let x = n;
  for (let d = D; d > 0; d--) {
    // Re-make step d's choice on diagonal k.
    let xDel = -1;
    const vd = valueAt(d - 1, k - 1);
    if (vd >= 0 && vd < n) xDel = vd + 1;
    let xIns = -1;
    const vi = valueAt(d - 1, k + 1);
    if (vi >= 0 && vi - k - 1 < m) xIns = vi;
    let start;
    let nk;
    if (xDel >= xIns) {
      start = xDel;
      nk = k - 1;
    } else {
      start = xIns;
      nk = k + 1;
    }
    if (x > start) segs.push(start, start - k, x - start);
    x = nk === k - 1 ? start - 1 : start;
    k = nk;
  }
  // d = 0: the snake from (0, 0) on diagonal 0.
  if (x > 0) segs.push(0, 0, x);
  for (let i = segs.length - 3; i >= 0; i -= 3) out.push(a0 + segs[i], b0 + segs[i + 1], segs[i + 2]);
}

/**
 * The edit script of A[0, n) into B[0, m) as kept segments (old start, new start, length), in order, plus
 * nothing else: the change runs are the gaps between them.
 */
function keptSegments(A, n, B, m, nIds) {
  let prefix = 0;
  while (prefix < n && prefix < m && A[prefix] === B[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && A[n - 1 - suffix] === B[m - 1 - suffix]) suffix++;
  const out = [];
  if (prefix > 0) out.push(0, 0, prefix);
  diffMiddle(A, prefix, n - prefix - suffix, B, prefix, m - prefix - suffix, nIds, out);
  if (suffix > 0) out.push(n - suffix, m - suffix, suffix);
  return out;
}

/**
 * The hunks of a script: [oldStart, oldEnd, newStart, newEnd, firstChange, lastChange] per hunk, and the change runs
 * [o, p, dels, ins] per run, plus the deleted and inserted totals.
 */
function planPatch(segs, n, m) {
  // Change runs: the gaps between kept segments.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  const count = segs.length;
  for (let i = 0; i <= count; i += 3) {
    const so = i < count ? segs[i] : n;
    const sp = i < count ? segs[i + 1] : m;
    if (so > o || sp > p) {
      changes.push(o, p, so - o, sp - p);
      deleted += so - o;
      inserted += sp - p;
    }
    if (i < count) {
      o = so + segs[i + 2];
      p = sp + segs[i + 2];
    }
  }
  // Hunks: runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (let c = 0; c < changes.length; c += 4) {
    const h = hunks.length;
    if (h > 0) {
      const prev = hunks[h - 1];
      const pc = prev[5];
      if (changes[c] - (changes[pc] + changes[pc + 2]) <= 2 * CONTEXT) {
        prev[5] = c;
        continue;
      }
    }
    hunks.push([0, 0, 0, 0, c, c]);
  }
  for (const h of hunks) {
    const f = h[4];
    const l = h[5];
    const oldStart = Math.max(0, changes[f] - CONTEXT);
    const newStart = changes[f + 1] - (changes[f] - oldStart);
    const after = Math.min(CONTEXT, n - (changes[l] + changes[l + 2]));
    h[0] = oldStart;
    h[1] = changes[l] + changes[l + 2] + after;
    h[2] = newStart;
    h[3] = changes[l + 1] + changes[l + 3] + after;
  }
  return { changes, hunks, deleted, inserted };
}

// ------------------------------------------------------------------------------------------------ string mode

function tokenize(text) {
  const parts = text.split('\n');
  const lines = [];
  const last = parts.length - 1;
  for (let i = 0; i < last; i++) lines.push(parts[i] + '\n');
  if (parts[last] !== '') lines.push(parts[last]);
  return lines;
}

/** makefun-diff's answer for { old, new } as a JS string (used by solve.js and as the fallback). */
function diffPatchString(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const a = tokenize(input.old);
  const b = tokenize(input.new);
  const n = a.length;
  const m = b.length;
  const ids = new Map();
  const A = new Int32Array(n);
  const B = new Int32Array(m);
  for (let i = 0; i < n; i++) {
    let id = ids.get(a[i]);
    if (id === undefined) {
      id = ids.size;
      ids.set(a[i], id);
    }
    A[i] = id;
  }
  for (let j = 0; j < m; j++) {
    let id = ids.get(b[j]);
    if (id === undefined) {
      id = ids.size;
      ids.set(b[j], id);
    }
    B[j] = id;
  }
  const segs = keptSegments(A, n, B, m, ids.size);
  const { changes, hunks, deleted, inserted } = planPatch(segs, n, m);
  const w = (op, line) => (line.endsWith('\n') ? op + line : op + line + '\n%\n');
  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    out.push(`@ ${h[0] + 1} ${h[1] - h[0]} ${h[2] + 1} ${h[3] - h[2]}\n`);
    let at = h[0];
    for (let c = h[4]; c <= h[5]; c += 4) {
      const co = changes[c];
      for (; at < co; at++) out.push(w('=', a[at]));
      for (let i = 0; i < changes[c + 2]; i++) out.push(w('-', a[co + i]));
      for (let i = 0; i < changes[c + 3]; i++) out.push(w('+', b[changes[c + 1] + i]));
      at = co + changes[c + 2];
    }
    for (; at < h[1]; at++) out.push(w('=', a[at]));
  }
  return out.join('');
}

// ------------------------------------------------------------------------------------------------ raw-bytes mode
//
// cases.json is JSON.stringify's output, so every string is in its canonical escaped form: two lines are the same code
// units exactly when their escaped bytes are the same. Lines are therefore cut, interned and compared on the escaped
// bytes of the file (a line ends after the two bytes `\n`), and the answers, which are JSON strings too, are written
// by copying those bytes. A case whose strings hold any non-canonical escape falls back to JSON.parse and string mode.

const BS = 0x5c; // backslash
const QUOTE = 0x22;

let buf; // the input bytes
let view; // a DataView over them

/** The end (index of the closing quote) of the JSON string whose first content byte is at s. */
function stringEnd(s) {
  let q = buf.indexOf(QUOTE, s);
  for (;;) {
    let b = q - 1;
    while (b >= s && buf[b] === BS) b--;
    if (((q - 1 - b) & 1) === 0) return q;
    q = buf.indexOf(QUOTE, q + 1);
  }
}

function skipWs(p) {
  for (;;) {
    const c = buf[p];
    if (c === 0x20 || c === 0x0a || c === 0x0d || c === 0x09) p++;
    else return p;
  }
}

/** Skips any JSON value at p; returns the position after it. */
function skipValue(p) {
  p = skipWs(p);
  const c = buf[p];
  if (c === QUOTE) return stringEnd(p + 1) + 1;
  if (c === 0x7b || c === 0x5b) {
    let depth = 0;
    for (;;) {
      const d = buf[p];
      if (d === QUOTE) {
        p = stringEnd(p + 1) + 1;
        continue;
      }
      if (d === 0x7b || d === 0x5b) depth++;
      else if (d === 0x7d || d === 0x5d) {
        depth--;
        if (depth === 0) return p + 1;
      }
      p++;
    }
  }
  while (p < buf.length) {
    const d = buf[p];
    if (d === 0x2c || d === 0x7d || d === 0x5d || d === 0x20 || d === 0x0a || d === 0x0d || d === 0x09) return p;
    p++;
  }
  return p;
}

/**
 * Walks the object at p, calling onKey(keyString, valueStart) for each member; onKey returns the position after the
 * value (or -1 to have it skipped). Returns the position after the object.
 */
function walkObject(p, onKey) {
  p = skipWs(p);
  if (buf[p] !== 0x7b) throw new Error('object expected');
  p = skipWs(p + 1);
  if (buf[p] === 0x7d) return p + 1;
  for (;;) {
    p = skipWs(p);
    const ks = p + 1;
    const ke = stringEnd(ks);
    const key = buf.latin1Slice(ks, ke);
    p = skipWs(ke + 1);
    if (buf[p] !== 0x3a) throw new Error('colon expected');
    p = skipWs(p + 1);
    let after = onKey(key, p);
    if (after < 0) after = skipValue(p);
    p = skipWs(after);
    if (buf[p] === 0x2c) {
      p++;
      continue;
    }
    if (buf[p] === 0x7d) return p + 1;
    throw new Error('bad object');
  }
}

// Scratch, reused between cases (it holds no answer, only room).
let lineStart = new Int32Array(1 << 17);
let lineEnd = new Int32Array(1 << 17);
let ids = new Int32Array(1 << 17);
let bare = new Uint8Array(1 << 17); // 1 for a line that ends its text with no newline
let table = new Int32Array(1 << 18);
let idHash = new Int32Array(1 << 17);
let idStart = new Int32Array(1 << 17);
let idLen = new Int32Array(1 << 17);
let nLines = 0;
let nIds = 0;
let mask = 0;

function growLines() {
  const size = lineStart.length * 2;
  const a = new Int32Array(size);
  const b = new Int32Array(size);
  const c = new Int32Array(size);
  const d = new Uint8Array(size);
  a.set(lineStart);
  b.set(lineEnd);
  c.set(ids);
  d.set(bare);
  lineStart = a;
  lineEnd = b;
  ids = c;
  bare = d;
}

function growIds() {
  const size = idHash.length * 2;
  const a = new Int32Array(size);
  const b = new Int32Array(size);
  const c = new Int32Array(size);
  a.set(idHash);
  b.set(idStart);
  c.set(idLen);
  idHash = a;
  idStart = b;
  idLen = c;
}

/** Whether the len bytes at s and at t are equal. */
function sameBytes(s, t, len) {
  let i = 0;
  for (; i + 4 <= len; i += 4) if (view.getInt32(s + i, true) !== view.getInt32(t + i, true)) return false;
  for (; i < len; i++) if (buf[s + i] !== buf[t + i]) return false;
  return true;
}

/** The id of the line buf[s, e), interning it when new. */
function intern(s, e) {
  const len = e - s;
  let h = len | 0;
  let i = s;
  for (; i + 4 <= e; i += 4) h = Math.imul(h ^ view.getInt32(i, true), 0x9e3779b1);
  for (; i < e; i++) h = Math.imul(h ^ buf[i], 0x01000193);
  h ^= h >>> 15;
  let slot = h & mask;
  for (;;) {
    const t = table[slot];
    if (t === 0) break;
    const id = t - 1;
    if (idHash[id] === h && idLen[id] === len && sameBytes(idStart[id], s, len)) return id;
    slot = (slot + 1) & mask;
  }
  if (nIds === idHash.length) growIds();
  const id = nIds++;
  idHash[id] = h;
  idStart[id] = s;
  idLen[id] = len;
  table[slot] = id + 1;
  return id;
}

/**
 * Cuts the escaped string buf[s, e) into lines (appended at nLines) and interns them. Returns false when the string
 * holds a non-canonical escape (JSON.stringify would have written it otherwise).
 */
function cutLines(s, e) {
  let ls = s;
  let p = s;
  for (;;) {
    let q = buf.indexOf(BS, p);
    if (q < 0 || q >= e) break;
    const c = buf[q + 1];
    if (c === 0x6e) {
      // \n: the line ends after it.
      if (nLines === lineStart.length) growLines();
      lineStart[nLines] = ls;
      lineEnd[nLines] = q + 2;
      ids[nLines] = intern(ls, q + 2);
      bare[nLines] = 0;
      nLines++;
      ls = q + 2;
      p = ls;
      continue;
    }
    if (c === 0x75) {
      if (!canonicalU(q + 2)) return false;
      p = q + 6;
      continue;
    }
    if (c !== 0x72 && c !== 0x22 && c !== BS && c !== 0x74 && c !== 0x62 && c !== 0x66) return false;
    p = q + 2;
  }
  if (ls < e) {
    if (nLines === lineStart.length) growLines();
    lineStart[nLines] = ls;
    lineEnd[nLines] = e;
    ids[nLines] = intern(ls, e);
    bare[nLines] = 1;
    nLines++;
  }
  return true;
}

function hexValue(c) {
  if (c >= 0x30 && c <= 0x39) return c - 0x30;
  if (c >= 0x61 && c <= 0x66) return c - 0x61 + 10;
  return -1; // upper-case hex is never JSON.stringify's
}

/** Whether \uXXXX (its hex at p) is how JSON.stringify writes that code unit. */
function canonicalU(p) {
  let v = 0;
  for (let i = 0; i < 4; i++) {
    const h = hexValue(buf[p + i]);
    if (h < 0) return false;
    v = v * 16 + h;
  }
  if (v >= 0xd800 && v <= 0xdfff) return true; // a lone surrogate
  if (v >= 0x20) return false;
  return v !== 0x08 && v !== 0x09 && v !== 0x0a && v !== 0x0c && v !== 0x0d;
}

// The output.
let out;
let op = 0;

function ensureOut(extra) {
  if (op + extra <= out.length) return;
  let size = out.length * 2;
  while (size < op + extra) size *= 2;
  const o = Buffer.allocUnsafe(size);
  out.copy(o, 0, 0, op);
  out = o;
}

function putAscii(s) {
  for (let i = 0; i < s.length; i++) out[op++] = s.charCodeAt(i);
}

function putInt(v) {
  if (v >= 10) putInt((v / 10) | 0);
  out[op++] = 0x30 + (v % 10);
}

const NL0 = BS;
const NL1 = 0x6e;

/** Writes op char c and line li (its escaped bytes), with "\n%\n" after a line that has no newline. */
function putLine(c, li) {
  const s = lineStart[li];
  const e = lineEnd[li];
  out[op++] = c;
  if (e - s < 48) {
    for (let i = s; i < e; i++) out[op++] = buf[i];
  } else {
    buf.copy(out, op, s, e);
    op += e - s;
  }
  if (bare[li] === 1) {
    out[op++] = NL0;
    out[op++] = NL1;
    out[op++] = 0x25;
    out[op++] = NL0;
    out[op++] = NL1;
  }
}

/** Writes the patch of one case, given its line arrays (old at [0, n), new at [n, n + m)) as a JSON string. */
function writePatch(n, m) {
  const A = ids.subarray(0, n);
  const B = ids.subarray(n, n + m);
  const segs = keptSegments(A, n, B, m, nIds);
  const { changes, hunks, deleted, inserted } = planPatch(segs, n, m);
  let bytes = 64 + hunks.length * 48;
  for (const h of hunks) {
    for (let i = h[0]; i < h[1]; i++) bytes += lineEnd[i] - lineStart[i] + 6;
    for (let c = h[4]; c <= h[5]; c += 4) {
      for (let i = 0; i < changes[c + 3]; i++) bytes += lineEnd[n + changes[c + 1] + i] - lineStart[n + changes[c + 1] + i] + 6;
    }
  }
  ensureOut(bytes);
  out[op++] = QUOTE;
  putAscii('makefun-diff/1 old=');
  putInt(n);
  putAscii(' new=');
  putInt(m);
  putAscii(' hunks=');
  putInt(hunks.length);
  putAscii(' deleted=');
  putInt(deleted);
  putAscii(' inserted=');
  putInt(inserted);
  out[op++] = NL0;
  out[op++] = NL1;
  for (const h of hunks) {
    putAscii('@ ');
    putInt(h[0] + 1);
    out[op++] = 0x20;
    putInt(h[1] - h[0]);
    out[op++] = 0x20;
    putInt(h[2] + 1);
    out[op++] = 0x20;
    putInt(h[3] - h[2]);
    out[op++] = NL0;
    out[op++] = NL1;
    let at = h[0];
    for (let c = h[4]; c <= h[5]; c += 4) {
      const co = changes[c];
      for (; at < co; at++) putLine(0x3d, at);
      for (let i = 0; i < changes[c + 2]; i++) putLine(0x2d, co + i);
      const cp = n + changes[c + 1];
      for (let i = 0; i < changes[c + 3]; i++) putLine(0x2b, cp + i);
      at = co + changes[c + 2];
    }
    for (; at < h[1]; at++) putLine(0x3d, at);
  }
  out[op++] = QUOTE;
}

/** One case from the input object at p: writes its answer; returns the position after the object. */
function solveCase(p) {
  let os = -1;
  let oe = -1;
  let ns = -1;
  let ne = -1;
  const after = walkObject(p, (key, v) => {
    if (key !== 'old' && key !== 'new') return -1;
    if (buf[v] !== QUOTE) return -1;
    const e = stringEnd(v + 1);
    if (key === 'old') {
      os = v + 1;
      oe = e;
    } else {
      ns = v + 1;
      ne = e;
    }
    return e + 1;
  });
  let ok = os >= 0 && ns >= 0;
  if (ok) {
    // Fresh line ids for this case: nothing carries over from the case before.
    const lines = (oe - os + ne - ns) >> 3;
    let size = 1 << 12;
    while (size < lines * 2) size *= 2;
    if (table.length < size) table = new Int32Array(size);
    else table.fill(0, 0, size);
    mask = size - 1;
    nLines = 0;
    nIds = 0;
    ok = cutLines(os, oe);
    const n = nLines;
    ok = ok && cutLines(ns, ne);
    if (ok) writePatch(n, nLines - n);
  }
  if (!ok) {
    const answer = JSON.stringify(diffPatchString(JSON.parse(buf.toString('utf8', p, after))));
    ensureOut(Buffer.byteLength(answer) + 8);
    op += out.write(answer, op);
  }
  return after;
}

function main() {
  const fs = require('node:fs');
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  buf = fs.readFileSync(inDir + '/cases.json');
  view = new DataView(buf.buffer, buf.byteOffset, buf.byteLength);
  out = Buffer.allocUnsafe((buf.length >> 1) + 65536);
  op = 0;
  let p = skipWs(0);
  if (buf[p] !== 0x5b) throw new Error('array expected');
  out[op++] = 0x5b;
  p = skipWs(p + 1);
  let first = true;
  while (buf[p] !== 0x5d) {
    if (!first) out[op++] = 0x2c;
    first = false;
    // One case: {"id": ..., "input": {...}}.
    p = walkObject(p, (key, v) => (key === 'input' ? solveCase(v) : -1));
    p = skipWs(p);
    if (buf[p] === 0x2c) p = skipWs(p + 1);
  }
  out[op++] = 0x5d;
  fs.writeFileSync(outDir + '/answers.json', out.subarray(0, op));
}

module.exports = { diffPatchString, keptSegments, planPatch, main };
