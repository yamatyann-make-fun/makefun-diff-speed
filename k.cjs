'use strict';
// The WebAssembly kernels of the raw-bytes mode, written for w.cjs (see d.cjs for the same steps in JS and the
// reasoning behind them). Every array lives in the one memory; the header at address 0 holds their bases and the
// counts, as the H offsets below name them. All arrays are i32 unless noted.

const H = {
  NLINES: 0, NIDS: 4, MASK: 8,
  LS: 16, LE: 20, ID: 24, BR: 28, TAB: 32, IH: 36, IST: 40, ILN: 44, ILI: 48, CAPL: 52, CAPI: 56,
  CA: 60, CB: 64, PB: 68, XA: 72, RA: 76, XB: 80, RB: 84, SPI: 88, SMI: 92, SPJ: 96, SMJ: 100, F1: 104, F2: 108,
  LO: 112, HI: 116, AT: 120, TR: 124, TRCAP: 128, SEG: 136, CH: 144,
  PREF: 156, SUF: 160, A0: 164, B0: 168, NN: 172, MM: 176, OUT: 180, FS: 184, GEN: 188, NARROW: 192, OLDE: 196, OLDB: 200, NEWE: 204, NEWB: 208, NOLD: 212,
};

const BIG = 0x3fffffff;

// Small helpers for the DSL.
const at = (base, i) => ['+', base, ['<<', i, 2]];
const ld = (base, i) => ['load', at(base, i)];
const st = (base, i, v) => ['store', at(base, i), v];
const hdr = (off) => ['load', 0, off];
const set = (x, e) => ['set', x, e];
const inc = (x, by = 1) => ['set', x, ['+', x, by]];
const imul = (a, b) => ['*', a, b];

/** Loads header bases into locals of the same names. */
const loadHdr = (pairs) => pairs.map(([x, off]) => set(x, hdr(off)));

// ---------------------------------------------------------------- canonical \uXXXX (its hex at p)
const hexval = {
  name: 'hexval', params: ['c'], result: true, body: [
    ['if', ['&&', ['>=', 'c', 0x30], ['<=', 'c', 0x39]], [['return', ['-', 'c', 0x30]]]],
    ['if', ['&&', ['>=', 'c', 0x61], ['<=', 'c', 0x66]], [['return', ['-', 'c', 0x57]]]],
    ['return', -1],
  ],
};
const canonU = {
  name: 'canonU', params: ['p'], locals: ['v', 'i', 'h'], result: true, body: [
    set('v', 0),
    ['for', [set('i', 0)], ['<', 'i', 4], [inc('i')], [
      set('h', ['call', 'hexval', ['load8', ['+', 'p', 'i']]]),
      ['if', ['<', 'h', 0], [['return', 0]]],
      set('v', ['+', ['<<', 'v', 4], 'h']),
    ]],
    ['if', ['&&', ['>=', 'v', 0xd800], ['<=', 'v', 0xdfff]], [['return', 1]]],
    ['if', ['>=', 'v', 0x20], [['return', 0]]],
    ['return', ['!', ['||', ['||', ['==', 'v', 8], ['==', 'v', 9]], ['||', ['||', ['==', 'v', 10], ['==', 'v', 12]], ['==', 'v', 13]]]]],
  ],
};

// ---------------------------------------------------------------- cut: lines of buf[s, e) (nOld >= 0: the new text)
// Returns 1, 0 for a non-canonical escape, -1 when the line or id capacity is reached. A table slot holds
// (the hash's top 11 bits << 21) | (id + 1), 0 when empty (the table is cleared for each case); an id keeps only its
// first line (ILI), whose bytes every later line with that hash is compared with in full.
//
// The new text (nOld >= 0) is first compared, sixteen bytes at a time, with the old text from the old line after the
// one its previous line matched: the texts are mostly the same, so most of its lines are taken from there in runs,
// each line whose bytes are all equal (equal bytes from a line's start parse the same, so it is that old line
// exactly; a bare old line only when it also ends the new text). The rest is scanned sixteen bytes at a time for
// backslashes (the escapes), and each line is hashed from its length and its first and last bytes (masked to the
// line when it is short), so the hash only depends on the line's bytes; equal hashes are then compared in full.
//
// Only each line's start is kept (LS): a line ends where the next one starts, except the last line of each text,
// which ends at the text's end (OLDE / NEWE in the header) and is bare (no newline) when OLDB / NEWB says so.
const K1 = 0x9e3779b97f4a7c15n;
const K2 = 0xc2b2ae3d27d4eb4fn;
const cut = {
  name: 'cut', export: true, params: ['s', 'e', 'nOld'],
  locals: ['ls', 'lastBare', 'lid', 'oldBare', 'tab', 'msk', 'ili', 'capl', 'capi', 'nl', 'ni', 'pq',
    'p', 'isBare', 'c', 'len', 'hh', 'slot', 'id', 'o', 'i', 'os', 'lstart', 'k', 'k2', 'e2', 't', 'lim', 'q', 'delta',
    'oldEnd', 'mk'],
  locals64: ['h', 'x'],
  locals128: ['bsv'],
  result: true,
  body: [
    ...loadHdr([['ls', H.LS], ['lid', H.ID], ['oldBare', H.OLDB], ['tab', H.TAB], ['msk', H.MASK],
      ['ili', H.ILI], ['capl', H.CAPL], ['capi', H.CAPI],
      ['nl', H.NLINES], ['ni', H.NIDS]]),
    set('bsv', ['splat8', 0x5c]),
    set('pq', ['?', ['>', 'nOld', 0], 0, -1]),
    set('oldEnd', ['?', ['>', 'nOld', 0], hdr(H.OLDE), 0]),
    set('lastBare', 0),
    set('lstart', 's'),
    set('p', 's'),
    set('isBare', 0),
    ['loop', [
      ['if', ['>=', 'nl', 'capl'], [['return', -1]]],
      // A run of lines equal to the old text's from the predicted old line on (new text only).
      ['if', ['&&', ['&&', ['>=', 'pq', 0], ['<', 'pq', 'nOld']], ['==', 'p', 'lstart']], [
        set('os', ld('ls', 'pq')),
        set('lim', ['-', 'e', 'lstart']),
        ['if', ['<', ['-', 'oldEnd', 'os'], 'lim'], [set('lim', ['-', 'oldEnd', 'os'])]],
        set('i', 0),
        ['loop', [
          ['if', ['>', ['+', 'i', 16], 'lim'], [
            ['while', ['&&', ['<', 'i', 'lim'], ['==', ['load8', ['+', 'os', 'i']], ['load8', ['+', 'lstart', 'i']]]], [inc('i')]],
            ['break'],
          ]],
          set('mk', ['bitmask8', ['eq8', ['v128load', ['+', 'os', 'i']], ['v128load', ['+', 'lstart', 'i']]]]),
          ['if', ['!=', 'mk', 0xffff], [set('i', ['+', 'i', ['ctz', ['^', 'mk', 0xffff]]]), ['break']]],
          inc('i', 16),
        ]],
        // Bytes [0, i) are equal: every old line wholly inside them is a new line.
        set('delta', ['-', 'lstart', 'os']),
        set('q', 'pq'),
        ['while', ['&&', ['<', 'q', 'nOld'], ['<=', ['-', ['?', ['==', 'q', ['-', 'nOld', 1]], 'oldEnd', ld('ls', ['+', 'q', 1])], 'os'], 'i']], [
          // The old text's bare last line is this text's line only when it also ends this text.
          ['if', ['&&', ['&&', ['==', 'q', ['-', 'nOld', 1]], 'oldBare'], ['!=', ['+', 'oldEnd', 'delta'], 'e']], [['break']]],
          ['if', ['>=', 'nl', 'capl'], [['return', -1]]],
          st('ls', 'nl', ['+', ld('ls', 'q'), 'delta']),
          st('lid', 'nl', ld('lid', 'q')),
          inc('nl'),
          inc('q'),
        ]],
        ['if', ['>', 'q', 'pq'], [
          set('pq', 'q'),
          set('lastBare', 0),
          ['if', ['&&', ['==', 'q', 'nOld'], 'oldBare'], [set('lastBare', 1), ['break']]],
          set('lstart', ['+', ['?', ['==', 'q', 'nOld'], 'oldEnd', ld('ls', 'q')], 'delta']),
          set('p', 'lstart'),
          ['continue'],
        ]],
      ]],
      // Scan for the next backslash, sixteen bytes at a time.
      ['loop', [
        ['if', ['>', ['+', 'p', 16], 'e'], [
          ['while', ['&&', ['<', 'p', 'e'], ['!=', ['load8', 'p'], 0x5c]], [inc('p')]],
          ['break'],
        ]],
        set('mk', ['bitmask8', ['eq8', ['v128load', 'p'], 'bsv']]),
        ['if', ['!=', 'mk', 0], [set('p', ['+', 'p', ['ctz', 'mk']]), ['break']]],
        inc('p', 16),
      ]],
      ['if', ['>=', 'p', 'e'], [
        ['if', ['>=', 'lstart', 'e'], [['break']]],
        set('k', 'e'),
        set('isBare', 1),
      ], [
        set('c', ['load8', 'p', 1]),
        ['if', ['==', 'c', 0x75], [
          ['if', ['!', ['call', 'canonU', ['+', 'p', 2]]], [['return', 0]]],
          inc('p', 6),
          ['continue'],
        ]],
        ['if', ['!=', 'c', 0x6e], [
          ['if', ['!', ['||', ['||', ['||', ['==', 'c', 0x72], ['==', 'c', 0x22]], ['||', ['==', 'c', 0x5c], ['==', 'c', 0x74]]],
            ['||', ['==', 'c', 0x62], ['==', 'c', 0x66]]]], [['return', 0]]],
          inc('p', 2),
          ['continue'],
        ]],
        inc('p', 2),
        set('k', 'p'),
      ]],
      // The line [lstart, k): its hash from its length and first and last bytes, then its id.
      set('len', ['-', 'k', 'lstart']),
      ['if', ['>=', 'len', 16], [
        set('h', ['^64', ['*64', ['load64', 'lstart'], ['c64', K1]], ['load64', 'lstart', 8]]),
        set('h', ['^64', ['*64', 'h', ['c64', K2]], ['load64', ['-', 'k', 16]]]),
        set('h', ['^64', ['*64', 'h', ['c64', K1]], ['load64', ['-', 'k', 8]]]),
      ], [
        ['if', ['>=', 'len', 8], [
          set('h', ['^64', ['*64', ['load64', 'lstart'], ['c64', K1]], ['load64', ['-', 'k', 8]]]),
        ], [
          set('h', ['&64', ['load64', 'lstart'], ['-64', ['<<64', ['c64', 1n], ['ext', ['<<', 'len', 3]]], ['c64', 1n]]]),
        ]],
      ]],
      set('h', ['*64', 'h', ['c64', K2]]),
      set('hh', ['wrap', ['^64', 'h', ['>>>64', 'h', ['c64', 29n]]]]),
      set('hh', ['*', ['^', 'hh', 'len'], 0x85ebca6b | 0]),
      set('hh', ['^', 'hh', ['>>>', 'hh', 15]]),
      set('slot', ['&', 'hh', 'msk']),
      set('id', -1),
      ['loop', [
        set('t', ld('tab', 'slot')),
        ['if', ['==', 't', 0], [['break']]],
        set('c', ['-', ['&', 't', 0x1fffff], 1]),
        // The id's first line: where it starts and ends (the line before this one ends where this one starts; the old
        // text's last line ends at the old text's end).
        set('k2', ld('ili', 'c')),
        set('o', ld('ls', 'k2')),
        set('e2', ['?', ['&&', ['>', 'nOld', 0], ['==', 'k2', ['-', 'nOld', 1]]], 'oldEnd',
          ['?', ['<', ['+', 'k2', 1], 'nl'], ld('ls', ['+', 'k2', 1]), 'lstart']]),
        ['if', ['&&', ['==', ['>>>', 't', 21], ['>>>', 'hh', 21]], ['==', ['-', 'e2', 'o'], 'len']], [
          set('i', 0),
          ['while', ['&&', ['<=', ['+', 'i', 8], 'len'], ['==64', ['load64', ['+', 'o', 'i']], ['load64', ['+', 'lstart', 'i']]]], [inc('i', 8)]],
          ['if', ['>', ['+', 'i', 8], 'len'], [
            ['while', ['&&', ['<', 'i', 'len'], ['==', ['load8', ['+', 'o', 'i']], ['load8', ['+', 'lstart', 'i']]]], [inc('i')]],
            ['if', ['==', 'i', 'len'], [set('id', 'c'), ['break']]],
          ]],
        ]],
        set('slot', ['&', ['+', 'slot', 1], 'msk']),
      ]],
      ['if', ['<', 'id', 0], [
        ['if', ['>=', 'ni', 'capi'], [['return', -1]]],
        set('id', 'ni'),
        inc('ni'),
        st('ili', 'id', 'nl'),
        st('tab', 'slot', ['|', ['<<', ['>>>', 'hh', 21], 21], ['+', 'id', 1]]),
      ], [
        ['if', ['&&', ['>=', 'pq', 0], ['<', ld('ili', 'id'), 'nOld']], [set('pq', ['+', ld('ili', 'id'), 1])]],
      ]],
      st('ls', 'nl', 'lstart'),
      st('lid', 'nl', 'id'),
      set('lastBare', 'isBare'),
      inc('nl'),
      ['if', ['==', 'isBare', 1], [['break']]],
      set('lstart', 'k'),
    ]],
    ['store', 0, 'nl', H.NLINES],
    ['store', 0, 'ni', H.NIDS],
    ['if', ['<', 'nOld', 0], [
      ['store', 0, 'e', H.OLDE], ['store', 0, 'lastBare', H.OLDB], ['store', 0, 'nl', H.NOLD],
    ], [
      ['store', 0, 'e', H.NEWE], ['store', 0, 'lastBare', H.NEWB],
    ]],
    ['return', 1],
  ],
};

// ---------------------------------------------------------------- prep: prefix, suffix and the chain bound
// Old ids at ID[0, n), new at ID[n, n + m). Writes PREF, SUF, A0, B0, NN, MM; returns h(0, 0) of the middle, or -1
// when the middle has no old or no new line (no search needed).
const prep = {
  name: 'prep', export: true, params: ['n', 'm'],
  locals: ['lid', 'pre', 'suf', 'a0', 'b0', 'nn', 'mm', 'ca', 'cb', 'pb', 'xa', 'ra', 'xb', 'rb', 'spi', 'smi', 'spj',
    'smj', 'f1', 'f2', 'i', 'j', 'v', 'cv', 'nids', 'top', 'sEnd', 'vEnd', 'u', 'a', 'b', 't', 'p1', 'p2', 'fb', 'sv',
    'w', 'x', 'q'],
  result: true,
  body: [
    ...loadHdr([['lid', H.ID], ['ca', H.CA], ['cb', H.CB], ['pb', H.PB], ['xa', H.XA], ['ra', H.RA], ['xb', H.XB],
      ['rb', H.RB], ['spi', H.SPI], ['smi', H.SMI], ['spj', H.SPJ], ['smj', H.SMJ], ['f1', H.F1], ['f2', H.F2],
      ['nids', H.NIDS]]),
    set('pre', 0),
    ['while', ['&&', ['&&', ['<', 'pre', 'n'], ['<', 'pre', 'm']], ['==', ld('lid', 'pre'), ld('lid', ['+', 'n', 'pre'])]], [inc('pre')]],
    set('suf', 0),
    ['while', ['&&', ['&&', ['<', 'suf', ['-', 'n', 'pre']], ['<', 'suf', ['-', 'm', 'pre']]],
      ['==', ld('lid', ['-', ['-', 'n', 1], 'suf']), ld('lid', ['-', ['-', ['+', 'n', 'm'], 1], 'suf'])]], [inc('suf')]],
    set('a0', 'pre'),
    set('b0', ['+', 'n', 'pre']),
    set('nn', ['-', ['-', 'n', 'pre'], 'suf']),
    set('mm', ['-', ['-', 'm', 'pre'], 'suf']),
    ['store', 0, 'pre', H.PREF], ['store', 0, 'suf', H.SUF], ['store', 0, 'a0', H.A0], ['store', 0, 'b0', H.B0],
    ['store', 0, 'nn', H.NN], ['store', 0, 'mm', H.MM],
    ['if', ['||', ['==', 'nn', 0], ['==', 'mm', 0]], [['return', -1]]],
    // Counts of each id in the middles, and where an id sits in the new middle.
    ['fill', 'ca', 0, ['<<', 'nids', 2]],
    ['fill', 'cb', 0, ['<<', 'nids', 2]],
    ['for', [set('i', 0)], ['<', 'i', 'nn'], [inc('i')], [
      set('v', at('ca', ld('lid', ['+', 'a0', 'i']))),
      ['store', 'v', ['+', ['load', 'v'], 1]],
    ]],
    ['for', [set('j', 0)], ['<', 'j', 'mm'], [inc('j')], [
      set('v', ld('lid', ['+', 'b0', 'j'])),
      set('cv', at('cb', 'v')),
      ['store', 'cv', ['+', ['load', 'cv'], 1]],
      st('pb', 'v', 'j'),
    ]],
    // X: unique-or-pair lines before each position (the repeated lines before it are the rest, i - X).
    st('xa', 0, 0),
    ['for', [set('i', 0)], ['<', 'i', 'nn'], [inc('i')], [
      set('v', ld('lid', ['+', 'a0', 'i'])),
      set('cv', ld('cb', 'v')),
      ['if', ['||', ['==', 'cv', 0], ['&&', ['==', 'cv', 1], ['==', ld('ca', 'v'), 1]]], [
        st('xa', ['+', 'i', 1], ['+', ld('xa', 'i'), 1]),
      ], [
        st('xa', ['+', 'i', 1], ld('xa', 'i')),
      ]],
    ]],
    st('xb', 0, 0),
    ['for', [set('j', 0)], ['<', 'j', 'mm'], [inc('j')], [
      set('v', ld('lid', ['+', 'b0', 'j'])),
      set('cv', ld('ca', 'v')),
      ['if', ['||', ['==', 'cv', 0], ['&&', ['==', 'cv', 1], ['==', ld('cb', 'v'), 1]]], [
        st('xb', ['+', 'j', 1], ['+', ld('xb', 'j'), 1]),
      ], [
        st('xb', ['+', 'j', 1], ld('xb', 'j')),
      ]],
    ]],
    // Suffix minima (filled with BIG) and the Fenwick trees over j (position m - j + 1).
    // (Filled with the bytes 0x3f: every entry 0x3f3f3f3f, above any bound there is.)
    ['fill', 'spi', 0x3f, ['<<', ['+', 'nn', 1], 2]],
    ['fill', 'smi', 0x3f, ['<<', ['+', 'nn', 1], 2]],
    ['fill', 'spj', 0x3f, ['<<', ['+', 'mm', 1], 2]],
    ['fill', 'smj', 0x3f, ['<<', ['+', 'mm', 1], 2]],
    set('top', ['+', 'mm', 1]),
    ['fill', 'f1', 0x3f, ['<<', ['+', 'top', 1], 2]],
    ['fill', 'f2', 0x3f, ['<<', ['+', 'top', 1], 2]],
    set('sEnd', ['+', ld('xa', 'nn'), ld('xb', 'mm')]),
    set('vEnd', ['-', ['-', 'nn', ld('xa', 'nn')], ['-', 'mm', ld('xb', 'mm')]]),
    ['for', [set('t', 1)], ['<=', 't', 'top'], [set('t', ['+', 't', ['&', 't', ['-', 0, 't']]])], [
      ['if', ['<', ['+', 'sEnd', 'vEnd'], ld('f1', 't')], [st('f1', 't', ['+', 'sEnd', 'vEnd'])]],
      ['if', ['<', ['-', 'sEnd', 'vEnd'], ld('f2', 't')], [st('f2', 't', ['-', 'sEnd', 'vEnd'])]],
    ]],
    st('spi', 'nn', ['+', 'sEnd', 'vEnd']), st('smi', 'nn', ['-', 'sEnd', 'vEnd']),
    st('spj', 'mm', ['+', 'sEnd', 'vEnd']), st('smj', 'mm', ['-', 'sEnd', 'vEnd']),
    // The pairs in decreasing i.
    ['for', [set('i', ['-', 'nn', 1])], ['>=', 'i', 0], [set('i', ['-', 'i', 1])], [
      set('v', ld('lid', ['+', 'a0', 'i'])),
      ['if', ['||', ['!=', ld('ca', 'v'), 1], ['!=', ld('cb', 'v'), 1]], [['continue']]],
      set('j', ld('pb', 'v')),
      set('u', ['-', ['-', ['+', 'i', 1], ld('xa', ['+', 'i', 1])], ['-', ['+', 'j', 1], ld('xb', ['+', 'j', 1])]]),
      set('a', BIG),
      set('b', BIG),
      ['for', [set('t', ['-', 'mm', 'j'])], ['>', 't', 0], [set('t', ['-', 't', ['&', 't', ['-', 0, 't']]])], [
        set('x', ld('f1', 't')),
        ['if', ['<', 'x', 'a'], [set('a', 'x')]],
        set('x', ld('f2', 't')),
        ['if', ['<', 'x', 'b'], [set('b', 'x')]],
      ]],
      set('p1', ['-', 'a', 'u']),
      set('p2', ['+', 'b', 'u']),
      set('fb', ['+', ['-', ['-', 0, ld('xa', ['+', 'i', 1])], ld('xb', ['+', 'j', 1])], ['?', ['>', 'p1', 'p2'], 'p1', 'p2']]),
      set('sv', ['+', ['+', ld('xa', 'i'), ld('xb', 'j')], 'fb']),
      set('w', ['-', ['-', 'i', ld('xa', 'i')], ['-', 'j', ld('xb', 'j')]]),
      set('p1', ['+', 'sv', 'w']),
      set('p2', ['-', 'sv', 'w']),
      ['for', [set('t', ['+', ['-', 'mm', 'j'], 1])], ['<=', 't', 'top'], [set('t', ['+', 't', ['&', 't', ['-', 0, 't']]])], [
        ['if', ['<', 'p1', ld('f1', 't')], [st('f1', 't', 'p1')]],
        ['if', ['<', 'p2', ld('f2', 't')], [st('f2', 't', 'p2')]],
      ]],
      ['if', ['<', 'p1', ld('spi', 'i')], [st('spi', 'i', 'p1')]],
      ['if', ['<', 'p2', ld('smi', 'i')], [st('smi', 'i', 'p2')]],
      ['if', ['<', 'p1', ld('spj', 'j')], [st('spj', 'j', 'p1')]],
      ['if', ['<', 'p2', ld('smj', 'j')], [st('smj', 'j', 'p2')]],
    ]],
    ['for', [set('i', ['-', 'nn', 1])], ['>=', 'i', 0], [set('i', ['-', 'i', 1])], [
      ['if', ['<', ld('spi', ['+', 'i', 1]), ld('spi', 'i')], [st('spi', 'i', ld('spi', ['+', 'i', 1]))]],
      ['if', ['<', ld('smi', ['+', 'i', 1]), ld('smi', 'i')], [st('smi', 'i', ld('smi', ['+', 'i', 1]))]],
    ]],
    ['for', [set('j', ['-', 'mm', 1])], ['>=', 'j', 0], [set('j', ['-', 'j', 1])], [
      ['if', ['<', ld('spj', ['+', 'j', 1]), ld('spj', 'j')], [st('spj', 'j', ld('spj', ['+', 'j', 1]))]],
      ['if', ['<', ld('smj', ['+', 'j', 1]), ld('smj', 'j')], [st('smj', 'j', ld('smj', ['+', 'j', 1]))]],
    ]],
    // h(0, 0).
    set('u', ['-', ['-', 0, ld('xa', 0)], ['-', 0, ld('xb', 0)]]),
    set('q', ['-', ld('spi', 0), 'u']),
    set('x', ['+', ld('smi', 0), 'u']), ['if', ['>', 'x', 'q'], [set('q', 'x')]],
    set('x', ['-', ld('spj', 0), 'u']), ['if', ['>', 'x', 'q'], [set('q', 'x')]],
    set('x', ['+', ld('smj', 0), 'u']), ['if', ['>', 'x', 'q'], [set('q', 'x')]],
    set('q', ['-', ['-', 'q', ld('xa', 0)], ld('xb', 0)]),
    // For the search, the bound's terms are folded in place into per-x and per-y parts (rx = x - XA[x] repeated old
    // lines before x, ry likewise): h(x, y) = max(SPI'[x] + XB'[y], SMI'[x] - y, SPJ'[y] - x, SMJ'[y] + XA'[x]) with
    // SPI' = SPI - x, SMI' = SMI + x - 2 XA, XA' = x - 2 XA, XB' = y - 2 XB, SPJ' = SPJ + y - 2 XB, SMJ' = SMJ - y.
    ['for', [set('i', 0)], ['<=', 'i', 'nn'], [inc('i')], [
      st('spi', 'i', ['-', ld('spi', 'i'), 'i']),
      set('x', ['-', 'i', ['<<', ld('xa', 'i'), 1]]),
      st('smi', 'i', ['+', ld('smi', 'i'), 'x']),
      st('xa', 'i', 'x'),
    ]],
    ['for', [set('j', 0)], ['<=', 'j', 'mm'], [inc('j')], [
      set('x', ['-', 'j', ['<<', ld('xb', 'j'), 1]]),
      st('spj', 'j', ['+', ld('spj', 'j'), 'x']),
      st('smj', 'j', ['-', ld('smj', 'j'), 'j']),
      st('xb', 'j', 'x'),
    ]],
    ['return', 'q'],
  ],
};

// ---------------------------------------------------------------- search with bound U
// Returns the step reaching (nn, mm), -1 when the pruned search dies out, -2 when the trace is full.
//
// The beam variant (searchBeam(W)) is only a heuristic for U: each step keeps the points whose d + h is within W of
// the step's least, so it never dies out, and the step at which it reaches the end is the length of a real script,
// an upper bound on D for the exact search to use.
// Each row of the trace (step d: diagonals lo[d] .. hi[d] in steps of 2 from at[d]) has a dead point stored on each
// side, so a cell reads its two candidates from the row before with no range test: they are consecutive elements.
// The trace's element i: its address, value (-1 for a dead point) and store.
const trAt = (narrow, i) => ['+', 'tr', ['<<', i, narrow ? 1 : 2]];
const trLd = (narrow, i) => (narrow ? ['call', 'u16', ['load16', trAt(true, i)]] : ['load', trAt(false, i)]);
const trSt = (narrow, i, v) => [narrow ? 'store16' : 'store', trAt(narrow, i), v];
const u16 = { name: 'u16', params: ['v'], result: true, body: [['return', ['?', ['==', 'v', 0xffff], -1, 'v']]] };
// The narrow variants keep the trace as u16 (0xffff for a dead point), for a middle under 65535 old lines: half the
// pages of the i32 trace.
const makeSearch = (beam, narrow) => ({
  name: (beam ? 'searchBeam' : 'search') + (narrow ? '16' : ''), export: true, params: [beam ? 'W' : 'U'],
  locals: ['lid', 'a0', 'b0', 'n', 'm', 'lo', 'hi', 'stp', 'tr', 'cap', 'xa', 'ra', 'xb', 'rb', 'spi', 'smi', 'spj',
    'smj', 'x', 'top', 'd', 'pLo', 'pHi', 'pAt', 'kLo', 'kHi', 'width', 'base', 'first', 'last', 'slack', 'k', 'idx',
    'xDel', 'xIns', 'v', 'xx', 'yy', 'u', 'h', 'h2', 'skip', 'pa', 'pb', 'fs', 'fmin', 'j', 'U', 'W'].filter((x) => x !== (beam ? 'W' : 'U')),
  result: true,
  body: [
    ...loadHdr([['lid', H.ID], ['a0', H.A0], ['b0', H.B0], ['n', H.NN], ['m', H.MM], ['lo', H.LO], ['hi', H.HI],
      ['stp', H.AT], ['tr', H.TR], ['cap', H.TRCAP], ['xa', H.XA], ['ra', H.RA], ['xb', H.XB], ['rb', H.RB],
      ['spi', H.SPI], ['smi', H.SMI], ['spj', H.SPJ], ['smj', H.SMJ], ['fs', H.FS]]),
    ...(beam ? [set('U', ['+', 'n', 'm'])] : []),
    set('pa', at('lid', 'a0')),
    set('pb', at('lid', 'b0')),
    set('x', 0),
    ['while', ['&&', ['&&', ['<', 'x', 'n'], ['<', 'x', 'm']], ['==', ld('pa', 'x'), ld('pb', 'x')]], [inc('x')]],
    st('lo', 0, 0), st('hi', 0, 0), st('stp', 0, 1), trSt(narrow, 0, -1), trSt(narrow, 1, 'x'), trSt(narrow, 2, -1),
    ['if', ['&&', ['>=', 'x', 'n'], ['>=', 'x', 'm']], [['return', 0]]],
    set('top', 2), // the last row's right-hand dead point, which is the next row's left-hand one
    ['for', [set('d', 1)], ['<=', 'd', 'U'], [inc('d')], [
      set('pLo', ld('lo', ['-', 'd', 1])),
      set('pHi', ld('hi', ['-', 'd', 1])),
      set('pAt', ld('stp', ['-', 'd', 1])),
      ['if', ['<', 'pHi', 'pLo'], [['return', -1]]],
      set('kLo', ['-', 'pLo', 1]),
      set('kHi', ['+', 'pHi', 1]),
      ['if', ['<', 'kLo', ['-', 0, 'm']], [set('kLo', ['+', 'kLo', ['&', ['+', ['-', ['-', 0, 'm'], 'kLo'], 1], -2]])]],
      ['if', ['>', 'kHi', 'n'], [set('kHi', ['-', 'kHi', ['&', ['+', ['-', 'kHi', 'n'], 1], -2]])]],
      set('width', ['+', ['>>', ['-', 'kHi', 'kLo'], 1], 1]),
      ['if', ['>', ['+', ['+', 'top', 'width'], 2], 'cap'], [['return', -2]]],
      set('base', ['+', 'top', 1]),
      set('j', ['+', 'pAt', ['>>', ['-', ['-', 'kLo', 1], 'pLo'], 1]]), // the candidate by deletion of the first cell
      set('first', 0x7fffffff),
      set('last', -0x7fffffff),
      set('slack', ['-', 'U', 'd']),
      set('fmin', 0x7fffffff),
      ['for', [set('k', 'kLo'), set('idx', 'base')], ['<=', 'k', 'kHi'], [inc('k', 2), inc('idx'), inc('j')], [
        set('xDel', -1),
        set('v', trLd(narrow, 'j')),
        ['if', ['&&', ['>=', 'v', 0], ['<', 'v', 'n']], [set('xDel', ['+', 'v', 1])]],
        set('xIns', -1),
        set('v', trLd(narrow, ['+', 'j', 1])),
        ['if', ['&&', ['>=', 'v', 0], ['<', ['-', ['-', 'v', 'k'], 1], 'm']], [set('xIns', 'v')]],
        set('xx', ['?', ['>=', 'xDel', 'xIns'], 'xDel', 'xIns']),
        ['if', ['<', 'xx', 0], [trSt(narrow, 'idx', -1), ['continue']]],
        set('yy', ['-', 'xx', 'k']),
        ['while', ['&&', ['&&', ['<', 'xx', 'n'], ['<', 'yy', 'm']], ['==', ld('pa', 'xx'), ld('pb', 'yy')]], [inc('xx'), inc('yy')]],
        ['if', ['&&', ['>=', 'xx', 'n'], ['>=', 'yy', 'm']], [
          trSt(narrow, 'idx', 'xx'), st('lo', 'd', 'kLo'), st('hi', 'd', 'kHi'), st('stp', 'd', 'base'),
          ['return', 'd'],
        ]],
        // The bound h(xx, yy) (see prep for the folded parts).
        set('h', ['+', ld('spi', 'xx'), ld('xb', 'yy')]),
        set('h2', ['-', ld('smi', 'xx'), 'yy']), ['if', ['>', 'h2', 'h'], [set('h', 'h2')]],
        set('h2', ['-', ld('spj', 'yy'), 'xx']), ['if', ['>', 'h2', 'h'], [set('h', 'h2')]],
        set('h2', ['+', ld('smj', 'yy'), ld('xa', 'xx')]), ['if', ['>', 'h2', 'h'], [set('h', 'h2')]],
        ...(beam ? [
          trSt(narrow, 'idx', 'xx'),
          st('fs', ['-', 'idx', 'base'], 'h'),
          ['if', ['<', 'h', 'fmin'], [set('fmin', 'h')]],
        ] : [
          ['if', ['>', 'h', 'slack'], [trSt(narrow, 'idx', -1), ['continue']]],
          trSt(narrow, 'idx', 'xx'),
          ['if', ['<', 'k', 'first'], [set('first', 'k')]],
          set('last', 'k'),
        ]),
      ]],
      // The beam: keep what lies within W of the step's least bound (that one always stays).
      ...(beam ? [
        ['for', [set('k', 'kLo'), set('idx', 'base')], ['<=', 'k', 'kHi'], [inc('k', 2), inc('idx')], [
          ['if', ['<', trLd(narrow, 'idx'), 0], [['continue']]],
          ['if', ['>', ld('fs', ['-', 'idx', 'base']), ['+', 'fmin', 'W']], [trSt(narrow, 'idx', -1), ['continue']]],
          ['if', ['<', 'k', 'first'], [set('first', 'k')]],
          set('last', 'k'),
        ]],
      ] : []),
      ['if', ['<', 'last', 'first'], [st('lo', 'd', 1), st('hi', 'd', 0), st('stp', 'd', 'base'), ['return', -1]]],
      set('skip', ['>>', ['-', 'first', 'kLo'], 1]),
      ['if', ['>', 'skip', 0], [
        ['copy', trAt(narrow, 'base'), trAt(narrow, ['+', 'base', 'skip']), ['<<', ['+', ['>>', ['-', 'last', 'first'], 1], 1], narrow ? 1 : 2]],
      ]],
      st('lo', 'd', 'first'), st('hi', 'd', 'last'), st('stp', 'd', 'base'),
      set('top', ['+', ['+', 'base', ['>>', ['-', 'last', 'first'], 1]], 1]),
      trSt(narrow, 'top', -1),
    ]],
    ['return', -1],
  ],
});
const search = makeSearch(false, false);
const searchBeam = makeSearch(true, false);
const search16 = makeSearch(false, true);
const searchBeam16 = makeSearch(true, true);

// ---------------------------------------------------------------- backtrack: kept segments in order at SEG
const valueAt = {
  name: 'valueAt', params: ['d', 'k'], locals: ['lo', 'hi'], result: true, body: [
    set('lo', ld(hdr(H.LO), 'd')),
    set('hi', ld(hdr(H.HI), 'd')),
    ['if', ['||', ['<', 'k', 'lo'], ['>', 'k', 'hi']], [['return', -1]]],
    set('lo', ['+', ld(hdr(H.AT), 'd'), ['>>', ['-', 'k', 'lo'], 1]]),
    ['if', hdr(H.NARROW), [['return', ['call', 'u16', ['load16', ['+', hdr(H.TR), ['<<', 'lo', 1]]]]]]],
    ['return', ld(hdr(H.TR), 'lo')],
  ],
};
// Returns the number of segments (triples old start, new start, length, absolute line indices of each text).
// D < 0: no search was run (empty middle).
const back = {
  name: 'back', export: true, params: ['D'],
  locals: ['seg', 'pre', 'suf', 'n', 'm', 'nn', 'mm', 'k', 'x', 'd', 'xDel', 'xIns', 'v', 'start', 'nk', 'cnt', 'i',
    'j', 't'],
  result: true,
  body: [
    ...loadHdr([['seg', H.SEG], ['pre', H.PREF], ['suf', H.SUF], ['nn', H.NN], ['mm', H.MM]]),
    set('n', ['+', ['+', 'pre', 'nn'], 'suf']),
    set('m', ['+', ['+', 'pre', 'mm'], 'suf']),
    // Middle segments, last first, then reversed in place after the prefix's.
    set('cnt', 0),
    ['if', ['>', 'pre', 0], [st('seg', 0, 0), st('seg', 1, 0), st('seg', 2, 'pre'), set('cnt', 1)]],
    set('i', 'cnt'),
    ['if', ['>=', 'D', 0], [
      set('k', ['-', 'nn', 'mm']),
      set('x', 'nn'),
      ['for', [set('d', 'D')], ['>', 'd', 0], [set('d', ['-', 'd', 1])], [
        set('xDel', -1),
        set('v', ['call', 'valueAt', ['-', 'd', 1], ['-', 'k', 1]]),
        ['if', ['&&', ['>=', 'v', 0], ['<', 'v', 'nn']], [set('xDel', ['+', 'v', 1])]],
        set('xIns', -1),
        set('v', ['call', 'valueAt', ['-', 'd', 1], ['+', 'k', 1]]),
        ['if', ['&&', ['>=', 'v', 0], ['<', ['-', ['-', 'v', 'k'], 1], 'mm']], [set('xIns', 'v')]],
        ['if', ['>=', 'xDel', 'xIns'], [set('start', 'xDel'), set('nk', ['-', 'k', 1])], [set('start', 'xIns'), set('nk', ['+', 'k', 1])]],
        ['if', ['>', 'x', 'start'], [
          set('t', ['*', 'cnt', 3]),
          st('seg', 't', ['+', 'pre', 'start']),
          st('seg', ['+', 't', 1], ['+', 'pre', ['-', 'start', 'k']]),
          st('seg', ['+', 't', 2], ['-', 'x', 'start']),
          inc('cnt'),
        ]],
        set('x', ['?', ['==', 'nk', ['-', 'k', 1]], ['-', 'start', 1], 'start']),
        set('k', 'nk'),
      ]],
      ['if', ['>', 'x', 0], [
        set('t', ['*', 'cnt', 3]),
        st('seg', 't', 'pre'), st('seg', ['+', 't', 1], 'pre'), st('seg', ['+', 't', 2], 'x'),
        inc('cnt'),
      ]],
      // Reverse the middle's triples [i, cnt).
      set('j', ['-', 'cnt', 1]),
      ['while', ['<', 'i', 'j'], [
        set('t', 0),
        ['for', [], ['<', 't', 3], [inc('t')], [
          set('v', ld('seg', ['+', ['*', 'i', 3], 't'])),
          st('seg', ['+', ['*', 'i', 3], 't'], ld('seg', ['+', ['*', 'j', 3], 't'])),
          st('seg', ['+', ['*', 'j', 3], 't'], 'v'),
        ]],
        inc('i'),
        set('j', ['-', 'j', 1]),
      ]],
    ]],
    ['if', ['>', 'suf', 0], [
      set('t', ['*', 'cnt', 3]),
      st('seg', 't', ['-', 'n', 'suf']), st('seg', ['+', 't', 1], ['-', 'm', 'suf']), st('seg', ['+', 't', 2], 'suf'),
      inc('cnt'),
    ]],
    ['return', 'cnt'],
  ],
};

// ---------------------------------------------------------------- the patch, as a JSON string at OUT
// Writes the digits of v at p; returns the position after them.
const putInt = {
  name: 'putInt', params: ['p', 'v'], locals: ['q', 'n', 't'], result: true, body: [
    set('n', 1),
    set('t', 'v'),
    ['while', ['>=u', 't', 10], [set('t', ['/u', 't', 10]), inc('n')]],
    set('q', ['+', 'p', 'n']),
    ['loop', [
      set('q', ['-', 'q', 1]),
      ['store8', 'q', ['+', 0x30, ['%u', 'v', 10]]],
      set('v', ['/u', 'v', 10]),
      ['if', ['==', 'q', 'p'], [['break']]],
    ]],
    ['return', ['+', 'p', 'n']],
  ],
};
// Where line li ends (see cut: only the starts are kept), and whether it is bare (it ends its text with no newline).
const lineEnd = {
  name: 'lineEnd', params: ['li'], locals: ['n'], result: true, body: [
    set('n', hdr(H.NOLD)),
    ['if', ['==', 'li', ['-', 'n', 1]], [['return', hdr(H.OLDE)]]],
    ['if', ['==', 'li', ['-', hdr(H.NLINES), 1]], [['return', hdr(H.NEWE)]]],
    ['return', ld(hdr(H.LS), ['+', 'li', 1])],
  ],
};
const lineBare = {
  name: 'lineBare', params: ['li'], result: true, body: [
    ['if', ['==', 'li', ['-', hdr(H.NOLD), 1]], [['return', hdr(H.OLDB)]]],
    ['if', ['==', 'li', ['-', hdr(H.NLINES), 1]], [['return', hdr(H.NEWB)]]],
    ['return', 0],
  ],
};
// Writes op c and line li (old and new lines both index LS), "\n%\n" after a bare line; returns the new p.
const putLine = {
  name: 'putLine', params: ['p', 'c', 'li'], locals: ['s', 'e', 'len'], result: true, body: [
    ['store8', 'p', 'c'],
    inc('p'),
    set('s', ld(hdr(H.LS), 'li')),
    set('e', ['call', 'lineEnd', 'li']),
    set('len', ['-', 'e', 's']),
    ['copy', 'p', 's', 'len'],
    set('p', ['+', 'p', 'len']),
    ['if', ['call', 'lineBare', 'li'], [
      ['store', 'p', 0x5c256e5c], // the bytes 5c 6e 25 5c (backslash, n, %, backslash), then the n
      ['store8', 'p', 0x6e, 4],
      set('p', ['+', 'p', 5]),
    ]],
    ['return', 'p'],
  ],
};
const putStr = (p, s) => {
  const out = [];
  for (let i = 0; i < s.length; i++) out.push(['store8', p, s.charCodeAt(i), i]);
  out.push(inc(p, s.length));
  return out;
};
// Lines are absolute: old line o at o, new line q at n + q. Returns the output position after the closing quote, or
// -1 when the patch might not fit in the lim bytes from p (each line is written at most once, so the texts' bytes,
// six more per line and 64 per hunk bound it).
const patch = {
  name: 'patch', export: true, params: ['n', 'm', 'nseg', 'p', 'lim'],
  locals: ['seg', 'ch', 'nch', 'o', 'q', 'del', 'ins', 'i', 'so', 'sp', 'hunks', 'c', 'f', 'l', 'oldStart',
    'newStart', 'after', 'oldEnd', 'newEnd', 'a', 'co', 'cp', 'r', 'prevEnd', 'bound'],
  result: true,
  body: [
    ...loadHdr([['seg', H.SEG], ['ch', H.CH]]),
    // Change runs (o, p, dels, ins): the gaps between kept segments.
    set('nch', 0), set('o', 0), set('q', 0), set('del', 0), set('ins', 0),
    ['for', [set('i', 0)], ['<=', 'i', 'nseg'], [inc('i')], [
      ['if', ['<', 'i', 'nseg'], [set('so', ld('seg', ['*', 'i', 3])), set('sp', ld('seg', ['+', ['*', 'i', 3], 1]))],
        [set('so', 'n'), set('sp', 'm')]],
      ['if', ['||', ['>', 'so', 'o'], ['>', 'sp', 'q']], [
        set('c', ['<<', 'nch', 2]),
        st('ch', 'c', 'o'), st('ch', ['+', 'c', 1], 'q'), st('ch', ['+', 'c', 2], ['-', 'so', 'o']), st('ch', ['+', 'c', 3], ['-', 'sp', 'q']),
        inc('nch'),
        set('del', ['+', 'del', ['-', 'so', 'o']]),
        set('ins', ['+', 'ins', ['-', 'sp', 'q']]),
      ]],
      ['if', ['<', 'i', 'nseg'], [
        set('o', ['+', 'so', ld('seg', ['+', ['*', 'i', 3], 2])]),
        set('q', ['+', 'sp', ld('seg', ['+', ['*', 'i', 3], 2])]),
      ]],
    ]],
    // Hunks: count them first (runs at most 6 kept lines apart share one).
    set('hunks', 0),
    set('prevEnd', -100),
    ['for', [set('i', 0)], ['<', 'i', 'nch'], [inc('i')], [
      set('c', ['<<', 'i', 2]),
      ['if', ['||', ['==', 'i', 0], ['>', ['-', ld('ch', 'c'), 'prevEnd'], 6]], [inc('hunks')]],
      set('prevEnd', ['+', ld('ch', 'c'), ld('ch', ['+', 'c', 2])]),
    ]],
    set('bound', ['+', ['*', ['+', 'hunks', 2], 64], ['*', ['+', 'n', 'm'], 6]]),
    ['if', ['>', 'n', 0], [set('bound', ['+', 'bound', ['-', hdr(H.OLDE), ld(hdr(H.LS), 0)]])]],
    ['if', ['>', 'm', 0], [set('bound', ['+', 'bound', ['-', hdr(H.NEWE), ld(hdr(H.LS), 'n')]])]],
    ['if', ['>', 'bound', 'lim'], [['return', -1]]],
    ['store8', 'p', 0x22],
    inc('p'),
    ...putStr('p', 'makefun-diff/1 old='),
    set('p', ['call', 'putInt', 'p', 'n']),
    ...putStr('p', ' new='),
    set('p', ['call', 'putInt', 'p', 'm']),
    ...putStr('p', ' hunks='),
    set('p', ['call', 'putInt', 'p', 'hunks']),
    ...putStr('p', ' deleted='),
    set('p', ['call', 'putInt', 'p', 'del']),
    ...putStr('p', ' inserted='),
    set('p', ['call', 'putInt', 'p', 'ins']),
    ...putStr('p', '\\n'),
    set('f', 0),
    ['while', ['<', 'f', 'nch'], [
      // The hunk of runs [f, l].
      set('l', 'f'),
      ['while', ['&&', ['<', ['+', 'l', 1], 'nch'],
        ['<=', ['-', ld('ch', ['<<', ['+', 'l', 1], 2]), ['+', ld('ch', ['<<', 'l', 2]), ld('ch', ['+', ['<<', 'l', 2], 2])]], 6]], [inc('l')]],
      set('c', ['<<', 'f', 2]),
      set('oldStart', ld('ch', 'c')),
      set('oldStart', ['?', ['>', 'oldStart', 3], ['-', 'oldStart', 3], 0]),
      set('newStart', ['-', ld('ch', ['+', 'c', 1]), ['-', ld('ch', 'c'), 'oldStart']]),
      set('c', ['<<', 'l', 2]),
      set('after', ['-', 'n', ['+', ld('ch', 'c'), ld('ch', ['+', 'c', 2])]]),
      set('after', ['?', ['<', 'after', 3], 'after', 3]),
      set('oldEnd', ['+', ['+', ld('ch', 'c'), ld('ch', ['+', 'c', 2])], 'after']),
      set('newEnd', ['+', ['+', ld('ch', ['+', 'c', 1]), ld('ch', ['+', 'c', 3])], 'after']),
      ...putStr('p', '@ '),
      set('p', ['call', 'putInt', 'p', ['+', 'oldStart', 1]]),
      ['store8', 'p', 0x20], inc('p'),
      set('p', ['call', 'putInt', 'p', ['-', 'oldEnd', 'oldStart']]),
      ['store8', 'p', 0x20], inc('p'),
      set('p', ['call', 'putInt', 'p', ['+', 'newStart', 1]]),
      ['store8', 'p', 0x20], inc('p'),
      set('p', ['call', 'putInt', 'p', ['-', 'newEnd', 'newStart']]),
      ...putStr('p', '\\n'),
      set('a', 'oldStart'),
      ['for', [set('i', 'f')], ['<=', 'i', 'l'], [inc('i')], [
        set('c', ['<<', 'i', 2]),
        set('co', ld('ch', 'c')),
        ['while', ['<', 'a', 'co'], [set('p', ['call', 'putLine', 'p', 0x3d, 'a']), inc('a')]],
        ['for', [set('r', 0)], ['<', 'r', ld('ch', ['+', 'c', 2])], [inc('r')], [set('p', ['call', 'putLine', 'p', 0x2d, ['+', 'co', 'r']])]],
        set('cp', ['+', 'n', ld('ch', ['+', 'c', 1])]),
        ['for', [set('r', 0)], ['<', 'r', ld('ch', ['+', 'c', 3])], [inc('r')], [set('p', ['call', 'putLine', 'p', 0x2b, ['+', 'cp', 'r']])]],
        set('a', ['+', 'co', ld('ch', ['+', 'c', 2])]),
      ]],
      ['while', ['<', 'a', 'oldEnd'], [set('p', ['call', 'putLine', 'p', 0x3d, 'a']), inc('a')]],
      set('f', ['+', 'l', 1]),
    ]],
    ['store8', 'p', 0x22],
    ['return', ['+', 'p', 1]],
  ],
};

const FUNCS = [hexval, canonU, u16, cut, prep, search, searchBeam, search16, searchBeam16, valueAt, back, putInt, lineEnd,
  lineBare, putLine, patch];

module.exports = { H, FUNCS };
