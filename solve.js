// A fast drop-in for makefun-diff 1.0.0: run(input) returns the same
// makefun-diff/1 patch string the reference returns for { old, new }.
//
// The edit script follows the reference's rule exactly: the longest common
// prefix of lines is kept, then the longest common suffix of what remains,
// and between them a greedy Myers search runs from the first lines. On each
// diagonal the search keeps the path that reaches furthest into the old
// text; when a deletion and an insertion reach the same point the deletion
// is kept; no step moves past either text's end; every run of lines equal
// in both texts is followed as far as it goes; the first path to reach both
// ends is the script.
//
// Speed comes from the representation, not from a different algorithm:
// lines are mapped to small integer ids once, so every comparison in the
// search is an integer compare on flat typed arrays; the search stores the
// furthest point of every (edit count, diagonal) pair in one triangular
// Int32Array and allocates no per-step objects; the script is recovered by
// walking that table backwards with the same tie-break rule.

const KEEP = 0;
const DELETE = 1;
const INSERT = 2;

const CONTEXT = 3;

/** Cut a text into lines: each line keeps its trailing "\n"; a final line without one is kept as is. */
function tokenize(text) {
  const lines = [];
  let start = 0;
  for (;;) {
    const nl = text.indexOf('\n', start);
    if (nl === -1) break;
    lines.push(text.slice(start, nl + 1));
    start = nl + 1;
  }
  if (start < text.length) lines.push(text.slice(start));
  return lines;
}

/** Map every distinct line of both texts to a small integer id, so line equality is an integer compare. */
function lineIds(aLines, bLines) {
  const ids = new Map();
  let next = 0;
  const a = new Int32Array(aLines.length);
  for (let i = 0; i < aLines.length; i++) {
    const line = aLines[i];
    let id = ids.get(line);
    if (id === undefined) {
      id = next++;
      ids.set(line, id);
    }
    a[i] = id;
  }
  const b = new Int32Array(bLines.length);
  for (let i = 0; i < bLines.length; i++) {
    const line = bLines[i];
    let id = ids.get(line);
    if (id === undefined) {
      id = next++;
      ids.set(line, id);
    }
    b[i] = id;
  }
  return [a, b];
}

/**
 * The merged edit runs between a[a0..a1) and b[b0..b1) (id arrays), by the
 * greedy Myers search in the header. Positions here are counts of consumed
 * lines: x old lines and y new lines consumed, diagonal k = x - y. The
 * history table holds, for edit count d and diagonal k = -d + 2j, the
 * furthest x reached (after following equal lines), or -1 when no path
 * reaches that diagonal. Row d starts at d*(d+1)/2.
 */
function middleRuns(a, a0, a1, b, b0, b1) {
  const N = a1 - a0;
  const M = b1 - b0;
  if (N === 0 && M === 0) return [];

  let capacity = 65536;
  let hist = new Int32Array(capacity);

  // d = 0: follow equal lines from the start.
  let D = -1;
  {
    let x = 0;
    const limit = Math.min(N, M);
    while (x < limit && a[a0 + x] === b[b0 + x]) x++;
    hist[0] = x;
    if (x === N && x === M) D = 0;
  }

  let off = 0; // offset of row d - 1; row d starts d entries later
  for (let d = 1; D < 0; d++) {
    const poff = off;
    off += d;
    if (off + d >= capacity) {
      let grown = capacity * 2;
      while (grown <= off + d) grown *= 2;
      const next = new Int32Array(grown);
      next.set(hist);
      hist = next;
      capacity = grown;
    }
    for (let j = 0, pi = poff; j <= d; j++, pi++) {
      const k = -d + 2 * j;
      // Deletion candidate: from diagonal k - 1 (row d - 1, index j - 1),
      // one more old line consumed. Valid while that path exists and has
      // an old line left to consume. -2 marks "no candidate" (a real
      // candidate x is never below 0).
      let delX = -2;
      if (j > 0) {
        const xr = hist[pi - 1];
        if (xr >= 0 && xr < N) delX = xr + 1;
      }
      // Insertion candidate: from diagonal k + 1 (row d - 1, index j), one
      // more new line consumed. Valid while that path exists and has a new
      // line left to consume (its y is x - (k + 1)).
      let insX = -2;
      if (j < d) {
        const xa = hist[pi];
        if (xa >= 0 && xa - (k + 1) < M) insX = xa;
      }
      // The candidate further into the old text wins; a tie keeps the deletion.
      let x = delX >= insX ? delX : insX;
      if (x < 0) {
        hist[off + j] = -1;
        continue;
      }
      // Follow every line equal in both texts along this diagonal.
      const limit = M + k < N ? M + k : N;
      const bShift = b0 - k;
      while (x < limit && a[a0 + x] === b[bShift + x]) x++;
      hist[off + j] = x;
      if (x === N && x - k === M) {
        D = d;
        break;
      }
    }
  }

  // Walk the table backwards from (D, N - M), recomputing each step's
  // choice with the same rule, collecting [kind, count] runs in reverse.
  const reversed = [];
  let k = N - M;
  for (let d = D; d >= 1; d--) {
    const off = (d * (d + 1)) / 2;
    const poff = ((d - 1) * d) / 2;
    const j = (k + d) / 2;
    const x = hist[off + j];
    let delX = -2;
    if (j > 0) {
      const xr = hist[poff + j - 1];
      if (xr >= 0 && xr < N) delX = xr + 1;
    }
    let insX = -2;
    if (j < d) {
      const xa = hist[poff + j];
      if (xa >= 0 && xa - (k + 1) < M) insX = xa;
    }
    if (delX >= insX) {
      const snake = x - delX;
      if (snake > 0) reversed.push([KEEP, snake]);
      reversed.push([DELETE, 1]);
      k -= 1;
    } else {
      const snake = x - insX;
      if (snake > 0) reversed.push([KEEP, snake]);
      reversed.push([INSERT, 1]);
      k += 1;
    }
  }
  if (hist[0] > 0) reversed.push([KEEP, hist[0]]);
  reversed.reverse();

  // Merge neighbouring runs of the same kind.
  const runs = [];
  for (const [kind, count] of reversed) {
    const last = runs[runs.length - 1];
    if (last !== undefined && last.kind === kind) last.count += count;
    else runs.push({ kind, count });
  }
  return runs;
}

/** One patch line: the op, the line itself, and a "%" line after a line that ends its text with no newline. */
function written(op, line) {
  return line.charCodeAt(line.length - 1) === 10 ? op + line : op + line + '\n%\n';
}

/** The makefun-diff/1 patch of aLines into bLines for the given merged edit runs. */
function buildPatch(aLines, bLines, runs) {
  const n = aLines.length;
  const m = bLines.length;

  // Change runs: stretches of deletions and insertions between kept lines.
  const changes = [];
  let o = 0;
  let p = 0;
  let deleted = 0;
  let inserted = 0;
  for (const r of runs) {
    if (r.kind === KEEP) {
      o += r.count;
      p += r.count;
      continue;
    }
    let c = changes[changes.length - 1];
    if (c === undefined || c.o + c.dels !== o || c.p + c.ins !== p) {
      c = { o, p, dels: 0, ins: 0 };
      changes.push(c);
    }
    if (r.kind === DELETE) {
      c.dels += r.count;
      o += r.count;
      deleted += r.count;
    } else {
      c.ins += r.count;
      p += r.count;
      inserted += r.count;
    }
  }

  // Hunks: change runs at most 2 * CONTEXT kept lines apart share one.
  const hunks = [];
  for (const c of changes) {
    const h = hunks[hunks.length - 1];
    const prev = h === undefined ? undefined : h[h.length - 1];
    if (prev !== undefined && c.o - (prev.o + prev.dels) <= 2 * CONTEXT) h.push(c);
    else hunks.push([c]);
  }

  const out = [`makefun-diff/1 old=${n} new=${m} hunks=${hunks.length} deleted=${deleted} inserted=${inserted}\n`];
  for (const h of hunks) {
    const first = h[0];
    const last = h[h.length - 1];
    const oldStart = Math.max(0, first.o - CONTEXT);
    const newStart = first.p - (first.o - oldStart);
    const after = Math.min(CONTEXT, n - (last.o + last.dels));
    const oldEnd = last.o + last.dels + after;
    const newEnd = last.p + last.ins + after;
    out.push(`@ ${oldStart + 1} ${oldEnd - oldStart} ${newStart + 1} ${newEnd - newStart}\n`);
    let at = oldStart;
    for (const c of h) {
      for (; at < c.o; at++) out.push(written('=', aLines[at]));
      for (let i = 0; i < c.dels; i++) out.push(written('-', aLines[c.o + i]));
      for (let i = 0; i < c.ins; i++) out.push(written('+', bLines[c.p + i]));
      at = c.o + c.dels;
    }
    for (; at < oldEnd; at++) out.push(written('=', aLines[at]));
  }
  return out.join('');
}

/** The makefun-diff/1 patch of input.old into input.new, exactly as the reference returns it. */
export function run(input) {
  if (input === null || typeof input !== 'object' || typeof input.old !== 'string' || typeof input.new !== 'string') {
    throw new TypeError('makefun-diff: the input is { old, new }, two strings');
  }
  const aLines = tokenize(input.old);
  const bLines = tokenize(input.new);
  const n = aLines.length;
  const m = bLines.length;
  const [a, b] = lineIds(aLines, bLines);

  // The common prefix, then the common suffix of what is left.
  let prefix = 0;
  while (prefix < n && prefix < m && a[prefix] === b[prefix]) prefix++;
  let suffix = 0;
  while (suffix < n - prefix && suffix < m - prefix && a[n - 1 - suffix] === b[m - 1 - suffix]) suffix++;

  const runs = [];
  if (prefix > 0) runs.push({ kind: KEEP, count: prefix });
  for (const r of middleRuns(a, prefix, n - suffix, b, prefix, m - suffix)) runs.push(r);
  if (suffix > 0) runs.push({ kind: KEEP, count: suffix });

  return buildPatch(aLines, bLines, runs);
}
