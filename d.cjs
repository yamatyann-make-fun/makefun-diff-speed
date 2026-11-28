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
// Step 3 prunes points that provably cannot lie on the first path to reach both ends. h(x, y) is a lower bound on the
// edits any path needs from (x, y) to the end (see chainBound). With any U >= D (D the true edit count) every point on
// the reference's path has d + h <= D <= U, since that path is a shortest one. Dropping the other points only lowers
// values that are not on that path (values only ever fall when points are dropped), which never changes a choice made
// on the path: the candidate the reference keeps is unchanged and the other one can only be lower, so the same one
// wins, the deletion included on a tie. So the path found at step D is the reference's. If a guessed U is below D the
// pruned search dies out before reaching the end (it can never reach it earlier than D), and we retry with a larger U.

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
  const h0 = chainBound(A, a0, n, B, b0, m, nIds);
  // First guess: on the generated sets D is 1.02 to 1.05 times h(0, 0); a low guess only costs a retry.
  let U = h0 + (h0 >> 4) + 16;
  for (;;) {
    const D = search(A, a0, n, B, b0, m, U);
    if (D >= 0) {
      backtrack(A, a0, n, B, b0, m, D, out);
      return;
    }
    U = U + (U >> 3) + 16;
  }
}

// ------------------------------------------------------------------------------------------------ the bound h
//
// Lines of the middle fall in three kinds: unique to one side (their id is absent from the other side's middle),
// pairs (their id occurs exactly once on each side) and repeated (every other line). Take any path from P = (x, y)
// to the end and r the first pair it keeps (or the end itself). Between P and r it keeps no pair, so in the box
// A[x, i_r) x B[y, j_r) every unique and every pair line is deleted or inserted, and the repeated lines can only be
// kept among themselves, leaving at least |repeated old - repeated new| of them. From r on the path costs at least
// fb(r), the same bound taken from just after r. So
//
//   h(P) = min over pairs r with i_r >= x, j_r >= y (and the end) of  X(x..i_r) + Y(y..j_r) + |w(P, r)| + fb(r)
//
// with X, Y the unique-or-pair counts and w the repeated balance of the box. Every relaxation below takes a minimum
// over more candidates or replaces min |a| by max(min a, min -a), so each only lowers h and keeps it a lower bound:
// fb(q) drops nothing but the two-sided |w| (a Fenwick tree over j gives the pairs after q in both coordinates), and
// h(P) drops one of the two coordinate conditions (and takes the larger of the two results).

const BIG = 0x3fffffff;
let XA = new Int32Array(1 << 16);
let RA = new Int32Array(1 << 16);
let XB = new Int32Array(1 << 16);
let RB = new Int32Array(1 << 16);
let SPi = new Int32Array(1 << 16);
let SMi = new Int32Array(1 << 16);
let SPj = new Int32Array(1 << 16);
let SMj = new Int32Array(1 << 16);
let fen1 = new Int32Array(1 << 16);
let fen2 = new Int32Array(1 << 16);
let cntA = new Int32Array(1 << 16);
let cntB = new Int32Array(1 << 16);
let posB = new Int32Array(1 << 16);

function room(arr, size) {
  if (arr.length >= size) return arr;
  let s = arr.length;
  while (s < size) s *= 2;
  return new Int32Array(s);
}

/** Builds the arrays h reads for A[a0, a0+n) into B[b0, b0+m); returns h(0, 0). */
function chainBound(A, a0, n, B, b0, m, nIds) {
  cntA = room(cntA, nIds);
  cntB = room(cntB, nIds);
  posB = room(posB, nIds);
  cntA.fill(0, 0, nIds);
  cntB.fill(0, 0, nIds);
  for (let i = 0; i < n; i++) cntA[A[a0 + i]]++;
  for (let j = 0; j < m; j++) {
    const v = B[b0 + j];
    cntB[v]++;
    posB[v] = j;
  }
  XA = room(XA, n + 1);
  RA = room(RA, n + 1);
  XB = room(XB, m + 1);
  RB = room(RB, m + 1);
  XA[0] = 0;
  RA[0] = 0;
  for (let i = 0; i < n; i++) {
    const v = A[a0 + i];
    const cb = cntB[v];
    if (cb === 0 || (cb === 1 && cntA[v] === 1)) {
      XA[i + 1] = XA[i] + 1;
      RA[i + 1] = RA[i];
    } else {
      XA[i + 1] = XA[i];
      RA[i + 1] = RA[i] + 1;
    }
  }
  XB[0] = 0;
  RB[0] = 0;
  for (let j = 0; j < m; j++) {
    const v = B[b0 + j];
    const ca = cntA[v];
    if (ca === 0 || (ca === 1 && cntB[v] === 1)) {
      XB[j + 1] = XB[j] + 1;
      RB[j + 1] = RB[j];
    } else {
      XB[j + 1] = XB[j];
      RB[j + 1] = RB[j] + 1;
    }
  }
  SPi = room(SPi, n + 1);
  SMi = room(SMi, n + 1);
  SPj = room(SPj, m + 1);
  SMj = room(SMj, m + 1);
  SPi.fill(BIG, 0, n + 1);
  SMi.fill(BIG, 0, n + 1);
  SPj.fill(BIG, 0, m + 1);
  SMj.fill(BIG, 0, m + 1);
  // Fenwick trees over j for suffix minima: j is stored at position m - j + 1 (1 .. m + 1).
  fen1 = room(fen1, m + 2);
  fen2 = room(fen2, m + 2);
  fen1.fill(BIG, 0, m + 2);
  fen2.fill(BIG, 0, m + 2);
  const top = m + 1;
  // The end, (n, m), with fb = 0.
  const sEnd = XA[n] + XB[m];
  const vEnd = RA[n] - RB[m];
  fenPut(m - m + 1, top, sEnd + vEnd, sEnd - vEnd);
  SPi[n] = sEnd + vEnd;
  SMi[n] = sEnd - vEnd;
  SPj[m] = sEnd + vEnd;
  SMj[m] = sEnd - vEnd;
  // The pairs, in decreasing i.
  for (let i = n - 1; i >= 0; i--) {
    const v = A[a0 + i];
    if (cntA[v] !== 1 || cntB[v] !== 1) continue;
    const j = posB[v];
    // fb: from just after the pair, over the pairs after it in both coordinates.
    const u = RA[i + 1] - RB[j + 1];
    let a = BIG;
    let b = BIG;
    for (let t = m - j; t > 0; t -= t & -t) {
      if (fen1[t] < a) a = fen1[t];
      if (fen2[t] < b) b = fen2[t];
    }
    const p1 = a - u;
    const p2 = b + u;
    const fb = -XA[i + 1] - XB[j + 1] + (p1 > p2 ? p1 : p2);
    const sv = XA[i] + XB[j] + fb;
    const w = RA[i] - RB[j];
    fenPut(m - j + 1, top, sv + w, sv - w);
    if (sv + w < SPi[i]) SPi[i] = sv + w;
    if (sv - w < SMi[i]) SMi[i] = sv - w;
    if (sv + w < SPj[j]) SPj[j] = sv + w;
    if (sv - w < SMj[j]) SMj[j] = sv - w;
  }
  for (let x = n - 1; x >= 0; x--) {
    if (SPi[x + 1] < SPi[x]) SPi[x] = SPi[x + 1];
    if (SMi[x + 1] < SMi[x]) SMi[x] = SMi[x + 1];
  }
  for (let y = m - 1; y >= 0; y--) {
    if (SPj[y + 1] < SPj[y]) SPj[y] = SPj[y + 1];
    if (SMj[y + 1] < SMj[y]) SMj[y] = SMj[y + 1];
  }
  return bound(0, 0);
}

function fenPut(pos, top, v1, v2) {
  for (let t = pos; t <= top; t += t & -t) {
    if (v1 < fen1[t]) fen1[t] = v1;
    if (v2 < fen2[t]) fen2[t] = v2;
  }
}

/** h(x, y): a lower bound on the edits from (x, y) to the end. */
function bound(x, y) {
  const u = RA[x] - RB[y];
  let a = SPi[x] - u;
  let b = SMi[x] + u;
  if (b > a) a = b;
  b = SPj[y] - u;
  if (b > a) a = b;
  b = SMj[y] + u;
  if (b > a) a = b;
  return a - XA[x] - XB[y];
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

/**
 * The pruned greedy search with bound U; returns the step at which it reaches (n, m), or -1 if it dies out. One flat
 * loop with every array in a local, so that the (synchronous) on-stack replacement optimises all of it at once.
 */
function search(A, a0, n, B, b0, m, U) {
  // d = 0: diagonal 0, the snake from (0, 0).
  let x = 0;
  while (x < n && x < m && A[a0 + x] === B[b0 + x]) x++;
  stepLo[0] = 0;
  stepHi[0] = 0;
  stepAt[0] = 0;
  trace[0] = x;
  if (x >= n && x >= m) return 0;
  if (U + 2 > stepLo.length) growSteps(U + 2);
  const lo = stepLo;
  const hi = stepHi;
  const st = stepAt;
  const xa = XA;
  const ra = RA;
  const xb = XB;
  const rb = RB;
  const spi = SPi;
  const smi = SMi;
  const spj = SPj;
  const smj = SMj;
  let tr = trace;
  let top = 1;
  for (let d = 1; d <= U; d++) {
    const pLo = lo[d - 1];
    const pHi = hi[d - 1];
    const pAt = st[d - 1];
    if (pHi < pLo) return -1;
    let kLo = pLo - 1;
    let kHi = pHi + 1;
    if (kLo < -m) kLo += 2 * Math.ceil((-m - kLo) / 2);
    if (kHi > n) kHi -= 2 * Math.ceil((kHi - n) / 2);
    const width = ((kHi - kLo) >> 1) + 1;
    if (top + width > tr.length) {
      growTrace(top + width);
      tr = trace;
    }
    const at = top;
    let first = 0x7fffffff;
    let last = -0x7fffffff;
    const slack = U - d;
    for (let k = kLo, idx = at; k <= kHi; k += 2, idx++) {
      // Candidates from step d - 1: diagonal k - 1 (deletion) and k + 1 (insertion).
      let xDel = -1;
      if (k - 1 >= pLo && k - 1 <= pHi) {
        const v = tr[pAt + ((k - 1 - pLo) >> 1)];
        if (v >= 0 && v < n) xDel = v + 1;
      }
      let xIns = -1;
      if (k + 1 >= pLo && k + 1 <= pHi) {
        const v = tr[pAt + ((k + 1 - pLo) >> 1)];
        if (v >= 0 && v - k - 1 < m) xIns = v;
      }
      let xx = xDel >= xIns ? xDel : xIns;
      if (xx < 0) {
        tr[idx] = -1;
        continue;
      }
      let yy = xx - k;
      while (xx < n && yy < m && A[a0 + xx] === B[b0 + yy]) {
        xx++;
        yy++;
      }
      if (xx >= n && yy >= m) {
        tr[idx] = xx;
        lo[d] = kLo;
        hi[d] = kHi;
        st[d] = at;
        return d;
      }
      // Prune: a point whose bound h (see bound()) exceeds what is left of U lies on no path to the end within U.
      const u = ra[xx] - rb[yy];
      let h = spi[xx] - u;
      let h2 = smi[xx] + u;
      if (h2 > h) h = h2;
      h2 = spj[yy] - u;
      if (h2 > h) h = h2;
      h2 = smj[yy] + u;
      if (h2 > h) h = h2;
      if (h - xa[xx] - xb[yy] > slack) {
        tr[idx] = -1;
        continue;
      }
      tr[idx] = xx;
      if (k < first) first = k;
      last = k;
    }
    // Keep only the live span (dead ends trimmed) to bound the next step's range.
    if (last < first) {
      lo[d] = 1;
      hi[d] = 0;
      st[d] = at;
      return -1;
    }
    const skip = (first - kLo) >> 1;
    if (skip > 0) tr.copyWithin(at, at + skip, at + skip + ((last - first) >> 1) + 1);
    lo[d] = first;
    hi[d] = last;
    st[d] = at;
    top = at + ((last - first) >> 1) + 1;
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
// Thrown when a value runs past the bytes read so far (the WebAssembly mode reads its input a window at a time).
const MORE = { more: true };

function stringEnd(s) {
  let q = buf.indexOf(QUOTE, s);
  for (;;) {
    if (q < 0) throw MORE;
    let b = q - 1;
    while (b >= s && buf[b] === BS) b--;
    if (((q - 1 - b) & 1) === 0) return q;
    q = buf.indexOf(QUOTE, q + 1);
  }
}

function edge(p) {
  if (p >= buf.length) throw MORE;
  return p;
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
      const d = buf[edge(p)];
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
  p = edge(skipWs(p));
  if (buf[p] !== 0x7b) throw new Error('object expected');
  p = edge(skipWs(p + 1));
  if (buf[p] === 0x7d) return p + 1;
  for (;;) {
    p = edge(skipWs(p));
    const ks = p + 1;
    const ke = stringEnd(ks);
    const key = buf.latin1Slice(ks, ke);
    p = edge(skipWs(ke + 1));
    if (buf[p] !== 0x3a) throw new Error('colon expected');
    p = edge(skipWs(p + 1));
    let after = onKey(key, p);
    if (after < 0) after = skipValue(p);
    p = edge(skipWs(after));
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
let idLine = new Int32Array(1 << 17); // the first old line with the id, or -1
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
  const d = new Int32Array(size);
  a.set(idHash);
  b.set(idStart);
  c.set(idLen);
  d.set(idLine);
  idHash = a;
  idStart = b;
  idLen = c;
  idLine = d;
}

/** Whether the len bytes at s and at t are equal. */
function sameBytes(s, t, len) {
  let i = 0;
  for (; i + 4 <= len; i += 4) if (view.getInt32(s + i, true) !== view.getInt32(t + i, true)) return false;
  for (; i < len; i++) if (buf[s + i] !== buf[t + i]) return false;
  return true;
}

/** The id of the line buf[s, e), its bytes hashed to h, interning it when new. */
function intern(s, e, h) {
  const len = e - s;
  h = Math.imul(h ^ len, 0x85ebca6b);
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

function addLine(s, e, h, isBare) {
  if (nLines === lineStart.length) growLines();
  lineStart[nLines] = s;
  lineEnd[nLines] = e;
  ids[nLines] = intern(s, e, h);
  bare[nLines] = isBare;
  nLines++;
}

/**
 * Cuts the escaped string buf[s, e) into lines (appended at nLines) and interns them, in one pass that hashes each
 * line while it looks for escapes four bytes at a time. The hash only depends on a line's bytes: words are taken from
 * the line's start and from just after each escape, and the escapes' own bytes are hashed one by one. Returns false
 * when the string holds a non-canonical escape (JSON.stringify would have written it otherwise). Interning is inlined
 * (see intern()) so the whole pass is one loop for the optimiser.
 *
 * With nOld >= 0 (the new text, its old lines at [0, nOld)) each line is first compared with the old line after the
 * one the previous line matched: the texts are mostly the same, so most lines are taken from there with one compare
 * and no hash. Equal bytes from a line's start parse the same, so an equal old line is this line exactly (a bare old
 * line, which has no newline, only when it also ends this text).
 */
function cutLines(s, e, nOld) {
  const b = buf;
  const dv = view;
  const tab = table;
  const msk = mask;
  let lStart = lineStart;
  let lEnd = lineEnd;
  let lId = ids;
  let lBare = bare;
  let hHash = idHash;
  let hStart = idStart;
  let hLen = idLen;
  let hLine = idLine;
  let nl = nLines;
  let pq = nOld > 0 ? 0 : nOld; // the predicted old line (new text only)
  let ni = nIds;
  let ls = s;
  let p = s;
  let h = 0;
  let isBare = 0;
  for (;;) {
    if (pq >= 0 && pq < nOld && p === ls) {
      const os = lStart[pq];
      const len = lEnd[pq] - os;
      const ob = lBare[pq];
      if (ob === 0 ? ls + len <= e : ls + len === e) {
        let i = 0;
        for (; i + 4 <= len; i += 4) if (dv.getInt32(os + i, true) !== dv.getInt32(ls + i, true)) break;
        if (i + 4 > len) {
          for (; i < len; i++) if (b[os + i] !== b[ls + i]) break;
          if (i === len) {
            if (nl === lStart.length) {
              nLines = nl;
              growLines();
              lStart = lineStart;
              lEnd = lineEnd;
              lId = ids;
              lBare = bare;
            }
            lStart[nl] = ls;
            lEnd[nl] = ls + len;
            lId[nl] = lId[pq];
            lBare[nl] = ob;
            nl++;
            pq++;
            if (ob === 1) break;
            ls += len;
            p = ls;
            continue;
          }
        }
      }
    }
    while (p + 4 <= e) {
      const w = dv.getInt32(p, true);
      const t = w ^ 0x5c5c5c5c;
      if (((t - 0x01010101) & ~t & 0x80808080) !== 0) break; // a backslash in this word
      h = Math.imul(h ^ w, 0x9e3779b1);
      p += 4;
    }
    while (p < e && b[p] !== BS) {
      h = Math.imul(h ^ b[p], 0x01000193);
      p++;
    }
    let le;
    if (p >= e) {
      if (ls >= e) break;
      le = e;
      isBare = 1;
    } else {
      const c = b[p + 1];
      h = Math.imul(Math.imul(h ^ BS, 0x01000193) ^ c, 0x01000193);
      if (c === 0x75) {
        if (!canonicalU(p + 2)) return false;
        for (let k = p + 2; k < p + 6; k++) h = Math.imul(h ^ b[k], 0x01000193);
        p += 6;
        continue;
      }
      if (c !== 0x6e) {
        if (c !== 0x72 && c !== 0x22 && c !== BS && c !== 0x74 && c !== 0x62 && c !== 0x66) return false;
        p += 2;
        continue;
      }
      // A newline escape: the line ends after it.
      p += 2;
      le = p;
    }
    // The line [ls, le) with hash h: its id (intern(), inlined).
    const len = le - ls;
    let hh = Math.imul(h ^ len, 0x85ebca6b);
    hh ^= hh >>> 15;
    let slot = hh & msk;
    let id = -1;
    for (;;) {
      const t = tab[slot];
      if (t === 0) break;
      const c = t - 1;
      if (hHash[c] === hh && hLen[c] === len) {
        const o = hStart[c];
        let i = 0;
        for (; i + 4 <= len; i += 4) if (dv.getInt32(o + i, true) !== dv.getInt32(ls + i, true)) break;
        if (i + 4 > len) {
          for (; i < len; i++) if (b[o + i] !== b[ls + i]) break;
          if (i === len) {
            id = c;
            break;
          }
        }
      }
      slot = (slot + 1) & msk;
    }
    if (id < 0) {
      if (ni === hHash.length) {
        nIds = ni;
        growIds();
        hHash = idHash;
        hStart = idStart;
        hLen = idLen;
        hLine = idLine;
      }
      id = ni++;
      hHash[id] = hh;
      hStart[id] = ls;
      hLen[id] = len;
      hLine[id] = nOld < 0 ? nl : -1;
      tab[slot] = id + 1;
    } else if (pq >= 0 && hLine[id] >= 0) {
      pq = hLine[id] + 1;
    }
    if (nl === lStart.length) {
      nLines = nl;
      growLines();
      lStart = lineStart;
      lEnd = lineEnd;
      lId = ids;
      lBare = bare;
    }
    lStart[nl] = ls;
    lEnd[nl] = le;
    lId[nl] = id;
    lBare[nl] = isBare;
    nl++;
    if (isBare === 1) break;
    ls = le;
    h = 0;
  }
  nLines = nl;
  nIds = ni;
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
    ok = cutLines(os, oe, -1);
    const n = nLines;
    ok = ok && cutLines(ns, ne, n);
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

// ------------------------------------------------------------------------------------------------ WebAssembly mode
//
// The same steps as the raw-bytes mode, run by the kernels of k.cjs compiled by w.cjs: the input is read straight
// into the module's memory, the JSON is walked here, and each case's patch is written by the kernels into the output
// region, which is then written out as it stands. A case with a non-canonical escape takes the string mode.

function mainWasm() {
  const fs = require('node:fs');
  const { compile } = require('./w.cjs');
  const { H, FUNCS } = require('./k.cjs');
  const inDir = process.env.MAKEFUN_INPUT_DIR || '/input';
  const outDir = process.env.MAKEFUN_OUTPUT_DIR || '/output';
  const PAGE = 65536;
  const CHUNK = 1 << 20;
  const BEAM = 24;
  const align = (v) => (v + 7) & ~7;
  const fd = fs.openSync(inDir + '/cases.json', 'r');
  const size = fs.fstatSync(fd).size;
  // Memory: the header, the input window (read a chunk at a time, slid back to its start as cases are done, so only
  // about one case's bytes are ever resident), one answer's output, then the work arrays. Pages are only made
  // resident when first touched, so each region is sized for the worst case and costs only what it uses.
  const IN = 4096;
  const OUT = align(IN + size + CHUNK + 16);
  const WORK = align(OUT + 4 * size + 65536);
  const mem = new WebAssembly.Memory({ initial: Math.ceil(WORK / PAGE) + 1 });
  const kernels = new WebAssembly.Instance(new WebAssembly.Module(compile(FUNCS, 1)), { e: { m: mem } }).exports;
  let i32 = new Int32Array(mem.buffer, 0, 1024);
  let winLen = 0; // valid bytes at IN
  let fileOff = 0; // the file offset of the byte at IN + winLen
  const view = () => {
    buf = Buffer.from(mem.buffer, 0, IN + winLen);
  };
  const readMore = () => {
    if (fileOff >= size) return false;
    const want = Math.min(CHUNK, size - fileOff);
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
  let trCap = 1 << 21;
  let tabSize = 0;
  let gen = 0; // the stamp of the hash table's slots in use (see cut in k.cjs)
  const layout = (lines) => {
    capL = Math.min(lines, (1 << 21) - 16);
    tabSize = 1 << 12;
    while (tabSize < 2 * capL) tabSize *= 2;
    let a = WORK;
    const perLine = 4 + 4 + 3 + 10 + 3 + 3 + 4 + 2 + 8;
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
    i32[H.CAPI >> 2] = capL;
    i32[H.TRCAP >> 2] = trCap;
    take(H.TAB, tabSize);
    new Int32Array(mem.buffer, i32[H.TAB >> 2], tabSize).fill(0);
    gen = 0;
    for (const s of [H.LS, H.LE, H.ID, H.BR, H.IH, H.IST, H.ILN, H.ILI, H.CA, H.CB, H.PB]) take(s, capL + 2);
    for (const s of [H.XA, H.RA, H.XB, H.RB, H.SPI, H.SMI, H.SPJ, H.SMJ, H.F1, H.F2]) take(s, capL + 4);
    for (const s of [H.LO, H.HI, H.AT]) take(s, capL + 8);
    take(H.SEG, 3 * (capL + 4));
    take(H.CH, 4 * (capL + 4));
    take(H.FS, 2 * capL + 8);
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
    let op = OUT;
    const mb = Buffer.from(mem.buffer);
    mb[op++] = lead;
    lead = 0x2c;
    let ok = c.os >= 0 && c.ns >= 0;
    // A first guess at the lines (escaped lines here run about 40 bytes); too few only costs a retry.
    let guess = ((c.oe - c.os + c.ne - c.ns) / 24 + 1024) | 0;
    while (ok) {
      if (guess > capL) layout(guess);
      // Fresh line ids for this case: nothing carries over from the case before (a new stamp empties the table).
      if (++gen === 2048) {
        new Int32Array(mem.buffer, i32[H.TAB >> 2], tabSize).fill(0);
        gen = 1;
      }
      i32[H.GEN >> 2] = gen;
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
      const h0 = kernels.prep(n, m);
      let D = -1;
      if (h0 >= 0) {
        const most = i32[H.NN >> 2] + i32[H.MM >> 2];
        // U from the beam's script (an upper bound on D, most often D itself).
        let U = -2;
        while (U === -2) {
          U = kernels.searchBeam(BEAM);
          if (U === -2) {
            trCap *= 2;
            layout(capL);
          }
        }
        if (U < 0 || U > most) U = most;
        for (;;) {
          D = kernels.search(U);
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
      op = kernels.patch(n, m, nseg, op);
      break;
    }
    if (!ok) {
      const answer = JSON.stringify(diffPatchString(JSON.parse(buf.toString('utf8', c.p, c.after))));
      op += Buffer.from(mem.buffer).write(answer, op);
    }
    any = true;
    p = parse(caseEnd, (q) => {
      q = edge(skipWs(q));
      if (buf[q] === 0x2c) q = edge(skipWs(q + 1));
      return q;
    }).end;
    const ob = Buffer.from(mem.buffer);
    if (buf[p] === 0x5d) ob[op++] = 0x5d;
    fs.writeSync(ofd, ob, OUT, op - OUT);
  }
  if (!any) fs.writeSync(ofd, '[]');
  fs.closeSync(ofd);
  fs.closeSync(fd);
}

module.exports = { diffPatchString, keptSegments, planPatch, main, mainWasm };
