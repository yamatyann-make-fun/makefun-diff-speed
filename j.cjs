'use strict';
// A small JSON walker over raw bytes (shared by the drivers): it finds values without decoding them. The bytes are
// set with use(); a value that runs past their end throws MORE (the WebAssembly driver then reads more and retries).

const BS = 0x5c; // backslash
const QUOTE = 0x22;
let buf;

function use(b) {
  buf = b;
}

// Thrown when a value runs past the bytes read so far (the WebAssembly mode reads its input a window at a time).
const MORE = { more: true };

// A string that ran out of bytes is resumed where its search stopped (the bytes before it hold no quote at all), so
// reading a long string a piece at a time costs one scan of it. shift() moves that place with the bytes.
let pendS = -1;
let pendAt = -1;

function shift(delta) {
  pendS -= delta;
  pendAt -= delta;
}

function stringEnd(s) {
  let q = buf.indexOf(QUOTE, s === pendS ? pendAt : s);
  for (;;) {
    if (q < 0) {
      if (s !== pendS || buf.length > pendAt) {
        // Resume after the last quote seen (an escaped one), else after everything read.
        pendS = s;
        pendAt = Math.max(s, buf.length - 1);
        while (pendAt > s && buf[pendAt - 1] === BS) pendAt--;
      }
      throw MORE;
    }
    let b = q - 1;
    while (b >= s && buf[b] === BS) b--;
    if (((q - 1 - b) & 1) === 0) {
      if (s === pendS) pendS = -1;
      return q;
    }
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

module.exports = { MORE, QUOTE, use, shift, stringEnd, edge, skipWs, skipValue, walkObject };
