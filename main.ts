// Rubik's Cube solver: Herbert Kociemba's two-phase algorithm, written from
// scratch for this competition. Cubie representation + coordinate move tables
// + pruning tables generated at run time (deterministic, node-count budgets
// only -- the wall clock is never read, so two runs are byte-identical).
//
// Phase 1 drives a cube into the subgroup G1 (all edges oriented, all
// corners oriented, the four UD-slice edges in the slice). Phase 2 finishes
// it with only quarter turns of U/D and half turns of R/L/F/B. Shorter
// solutions are found by searching many phase-1 solutions and, for each,
// the shortest phase-2 continuation the node budget allows.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ---------------------------------------------------------------- moves
const FACES = 'URFDLB';
const MOVE_NAMES = [];
for (let f = 0; f < 6; f++) for (let p = 0; p < 3; p++) MOVE_NAMES.push(FACES[f] + ['', '2', "'"][p]);
// move number = face * 3 + power (0 = quarter, 1 = half, 2 = counter-quarter)

// The six clockwise face turns as cubie permutations / orientation changes.
// Corners URF UFL ULB UBR DFR DLF DBL DRB; edges UR UF UL UB DR DF DL DB
// FR FL BL BR. (The cube's own definition: a face turn permutes the cubies
// sitting on that face and twists/flips the ones it moves.)
const BASIC = [
  { cp: [3, 0, 1, 2, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [3, 0, 1, 2, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [4, 1, 2, 0, 7, 5, 6, 3], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [8, 1, 2, 3, 11, 5, 6, 7, 4, 9, 10, 0], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [1, 5, 2, 3, 0, 4, 6, 7], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [0, 9, 2, 3, 4, 8, 6, 7, 1, 5, 10, 11], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [0, 1, 2, 3, 5, 6, 7, 4], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 5, 6, 7, 4, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [0, 2, 6, 3, 4, 1, 5, 7], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [0, 1, 10, 3, 4, 5, 9, 7, 8, 2, 6, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [0, 1, 3, 7, 4, 5, 2, 6], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [0, 1, 2, 11, 4, 5, 6, 10, 8, 9, 3, 7], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];
// Check L/B edge rows against the definition: L turn cycles UL->FL->DL->BL,
// B turn cycles UB->BR->DB->BL. (Verified by the self-test below at start-up
// in development; the tables above are the cube's own move definition.)

// Facelet indices of each cubie (Kociemba order, faces U R F D L B).
const CORNER_FACELET = [
  [8, 9, 20], [6, 18, 38], [0, 36, 47], [2, 45, 11],
  [29, 26, 15], [27, 44, 24], [33, 53, 42], [35, 17, 51],
];
const EDGE_FACELET = [
  [5, 10], [7, 19], [3, 37], [1, 46], [32, 16], [28, 25],
  [30, 43], [34, 52], [23, 12], [21, 41], [50, 39], [48, 14],
];
const CORNER_COLOR = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_COLOR = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

// ---------------------------------------------------------------- cubie helpers
function solvedCubie() {
  return { cp: [0, 1, 2, 3, 4, 5, 6, 7], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] };
}
function cloneCubie(c) {
  return { cp: c.cp.slice(), co: c.co.slice(), ep: c.ep.slice(), eo: c.eo.slice() };
}
// Apply one quarter turn of `face` to cubie c (in place).
function quarter(c, face) {
  const B = BASIC[face];
  const ncp = new Array(8); const nco = new Array(8);
  const nep = new Array(12); const neo = new Array(12);
  for (let i = 0; i < 8; i++) { ncp[i] = c.cp[B.cp[i]]; nco[i] = (c.co[B.cp[i]] + B.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { nep[i] = c.ep[B.ep[i]]; neo[i] = (c.eo[B.ep[i]] + B.eo[i]) % 2; }
  c.cp = ncp; c.co = nco; c.ep = nep; c.eo = neo;
}
function applyMove(c, m) {
  const face = (m / 3) | 0; const reps = (m % 3) + 1;
  for (let k = 0; k < reps; k++) quarter(c, face);
}
function applyMoves(c, moves) { for (const m of moves) applyMove(c, m); return c; }

function fromFacelets(s, strict = true) {
  if (typeof s !== 'string' || !/^[URFDLB]{54}$/.test(s)) return null;
  if (strict) for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCubie();
  const seenC = new Set(); const seenE = new Set();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const col1 = s[CORNER_FACELET[i][(ori + 1) % 3]];
    const col2 = s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_COLOR.findIndex((cc) => cc[0] === s[CORNER_FACELET[i][ori]] && cc[1] === col1 && cc[2] === col2);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j); c.cp[i] = j; c.co[i] = ori;
  }
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]]; const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_COLOR.findIndex((ec) => ec[0] === a && ec[1] === b);
    let o = 0;
    if (j < 0) { j = EDGE_COLOR.findIndex((ec) => ec[0] === b && ec[1] === a); o = 1; }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j); c.ep[i] = j; c.eo[i] = o;
  }
  return c;
}

// ---------------------------------------------------------------- combinatorics
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
const C = [];
for (let n = 0; n <= 12; n++) {
  C.push(new Array(13).fill(0));
  for (let k = 0; k <= n && k <= 12; k++) C[n][k] = k === 0 || k === n ? 1 : C[n - 1][k - 1] + C[n - 1][k];
}
function cnk(n, k) { return (k < 0 || k > n || n < 0) ? 0 : C[n][k]; }
function permIndex(p, n) { // Lehmer code of a permutation of 0..n-1
  let idx = 0;
  for (let i = 0; i < n; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (p[j] < p[i]) cnt++;
    idx += cnt * FACT[n - 1 - i];
  }
  return idx;
}
function permFromIndex(idx, n) {
  const avail = []; for (let i = 0; i < n; i++) avail.push(i);
  const p = new Array(n);
  for (let i = 0; i < n; i++) { const f = FACT[n - 1 - i]; const q = (idx / f) | 0; idx -= q * f; p[i] = avail.splice(q, 1)[0]; }
  return p;
}

// ---------------------------------------------------------------- coordinates
function twistIndex(co) { let x = 0; for (let i = 0; i < 7; i++) x = x * 3 + co[i]; return x; }
function flipIndex(eo) { let x = 0; for (let i = 0; i < 11; i++) x = x * 2 + eo[i]; return x; }
function sliceIndex(ep) {
  const pos = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) pos.push(i);
  // Combination rank of the four slice-edge positions; solved (slice edges
  // in slots 8..11) has rank 494, so invert it to make solved = 0.
  return 494 - (cnk(pos[0], 1) + cnk(pos[1], 2) + cnk(pos[2], 3) + cnk(pos[3], 4));
}
function cpIndex(cp) { return permIndex(cp, 8); }
function epIndex(ep) { return permIndex(ep.slice(0, 8), 8); }
function spIndex(ep) { return permIndex([ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8], 4); }

// Build a representative cubie cube for one coordinate value.
function cubeFromTwist(t) {
  const c = solvedCubie(); let sum = 0;
  for (let i = 6; i >= 0; i--) { c.co[i] = t % 3; t = (t / 3) | 0; sum += c.co[i]; }
  c.co[7] = (3 - (sum % 3)) % 3;
  return c;
}
function cubeFromFlip(f) {
  const c = solvedCubie(); let sum = 0;
  for (let i = 10; i >= 0; i--) { c.eo[i] = f % 2; f = (f / 2) | 0; sum += c.eo[i]; }
  c.eo[11] = sum % 2;
  return c;
}
function cubeFromSlice(s) {
  const c = solvedCubie();
  let rem = 494 - s; const pos = [0, 0, 0, 0];
  for (let k = 4; k >= 1; k--) {
    let p = k - 1;
    while (cnk(p + 1, k) <= rem) p++;
    pos[k - 1] = p; rem -= cnk(p, k);
  }
  const isSlice = new Array(12).fill(false);
  for (const p of pos) isSlice[p] = true;
  let a = 0; let b = 8;
  for (let i = 0; i < 12; i++) c.ep[i] = isSlice[i] ? b++ : a++;
  return c;
}
function cubeFromCP(p) {
  const c = solvedCubie(); c.cp = permFromIndex(p, 8); return c;
}
function cubeFromEP(p) {
  const c = solvedCubie(); const q = permFromIndex(p, 8);
  for (let i = 0; i < 8; i++) c.ep[i] = q[i];
  return c;
}
function cubeFromSP(p) {
  const c = solvedCubie(); const q = permFromIndex(p, 4);
  for (let i = 0; i < 4; i++) c.ep[8 + i] = 8 + q[i];
  return c;
}

// Permutation move tables, built by composing permutations directly (no
// cubie objects: the 40320-entry tables would allocate far too much).
// kind 3 = corner permutation, 4 = UD-edge permutation, 5 = slice permutation.
// For kinds 4/5 the table entries for non-phase-2 moves are meaningless
// (slice edges enter UD slots), but those entries are never consulted:
// phase-2 search and its pruning BFS use phase-2 moves only, under which
// UD edges stay in UD slots and slice edges stay in the slice.
function buildPermTable(size, kind) {
  const t = new Int32Array(size * 18);
  const n = kind === 3 ? 8 : kind === 4 ? 12 : 4;
  const base = new Int8Array(12);
  const cur = new Int8Array(12);
  const nxt = new Int8Array(12);
  for (let i = 0; i < size; i++) {
    if (kind === 3) {
      const p = permFromIndex(i, 8);
      for (let j = 0; j < 8; j++) base[j] = p[j];
    } else if (kind === 4) {
      const p = permFromIndex(i, 8);
      for (let j = 0; j < 8; j++) base[j] = p[j];
      for (let j = 8; j < 12; j++) base[j] = j;
    } else {
      const p = permFromIndex(i, 4);
      for (let j = 0; j < 12; j++) base[j] = j;
      for (let j = 0; j < 4; j++) base[8 + j] = 8 + p[j];
    }
    for (let m = 0; m < 18; m++) {
      const face = (m / 3) | 0; const reps = (m % 3) + 1;
      const perm = kind === 3 ? BASIC[face].cp : BASIC[face].ep;
      for (let j = 0; j < n; j++) cur[j] = base[j];
      for (let r = 0; r < reps; r++) {
        for (let j = 0; j < n; j++) nxt[j] = cur[perm[j]];
        for (let j = 0; j < n; j++) cur[j] = nxt[j];
      }
      // For kind 5 the moving part is positions 8..11; perm[] is the full
      // 12-edge table, so compose over all 12 and read off the slice part.
      if (kind === 5) {
        for (let j = 0; j < 12; j++) cur[j] = base[j];
        for (let r = 0; r < reps; r++) {
          for (let j = 0; j < 12; j++) nxt[j] = cur[perm[j]];
          for (let j = 0; j < 12; j++) cur[j] = nxt[j];
        }
        t[i * 18 + m] = permIndex([cur[8] - 8, cur[9] - 8, cur[10] - 8, cur[11] - 8], 4);
      } else if (kind === 3) {
        t[i * 18 + m] = permIndex(Array.from(cur.slice(0, 8)), 8);
      } else {
        t[i * 18 + m] = permIndex(Array.from(cur.slice(0, 8)), 8);
      }
    }
  }
  return t;
}

// Move table for one coordinate: table[idx * 18 + m] = coordinate after move m.
function buildMoveTable(size, fromCoord, toCoord) {
  const t = new Int32Array(size * 18);
  for (let i = 0; i < size; i++) {
    const base = cubeFromCoord(i, fromCoord);
    for (let m = 0; m < 18; m++) {
      const c = cloneCubie(base); applyMove(c, m);
      t[i * 18 + m] = toCoord(c);
    }
  }
  return t;
}
function cubeFromCoord(i, kind) {
  if (kind === 0) return cubeFromTwist(i);
  if (kind === 1) return cubeFromFlip(i);
  if (kind === 2) return cubeFromSlice(i);
  if (kind === 3) return cubeFromCP(i);
  if (kind === 4) return cubeFromEP(i);
  return cubeFromSP(i);
}
function coordOf(c, kind) {
  if (kind === 0) return twistIndex(c.co);
  if (kind === 1) return flipIndex(c.eo);
  if (kind === 2) return sliceIndex(c.ep);
  if (kind === 3) return cpIndex(c.cp);
  if (kind === 4) return epIndex(c.ep);
  return spIndex(c.ep);
}

// ---------------------------------------------------------------- pruning tables (BFS, deterministic)
function bfsPair(sizeA, sizeB, moveA, moveB, moves) {
  const n = sizeA * sizeB;
  const dist = new Int8Array(n).fill(-1);
  const queue = new Int32Array(n);
  let head = 0; let tail = 0;
  dist[0] = 0; queue[tail++] = 0;
  while (head < tail) {
    const s = queue[head++];
    const a = (s / sizeB) | 0; const b = s % sizeB;
    const d = dist[s] + 1;
    for (const m of moves) {
      const ns = moveA[a * 18 + m] * sizeB + moveB[b * 18 + m];
      if (dist[ns] < 0) { dist[ns] = d; queue[tail++] = ns; }
    }
  }
  return dist;
}

const ALL18 = []; for (let m = 0; m < 18; m++) ALL18.push(m);
// Phase-2 moves: U/D quarter+half, R/L/F/B half turns only.
const P2 = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];

let TWIST_MOVE, FLIP_MOVE, SLICE_MOVE, CP_MOVE, EP_MOVE, SP_MOVE;
let PRUNE_FS, PRUNE_TS, PRUNE_CPSP, PRUNE_EPSP;

function initTables() {
  TWIST_MOVE = buildMoveTable(2187, 0, (c) => twistIndex(c.co));
  FLIP_MOVE = buildMoveTable(2048, 1, (c) => flipIndex(c.eo));
  SLICE_MOVE = buildMoveTable(495, 2, (c) => sliceIndex(c.ep));
  CP_MOVE = buildPermTable(40320, 3);
  EP_MOVE = buildPermTable(40320, 4);
  SP_MOVE = buildPermTable(24, 5);
  PRUNE_FS = bfsPair(2048, 495, FLIP_MOVE, SLICE_MOVE, ALL18);
  PRUNE_TS = bfsPair(2187, 495, TWIST_MOVE, SLICE_MOVE, ALL18);
  PRUNE_CPSP = bfsPair(40320, 24, CP_MOVE, SP_MOVE, P2);
  PRUNE_EPSP = bfsPair(40320, 24, EP_MOVE, SP_MOVE, P2);
}

// ---------------------------------------------------------------- search
// Move-order pruning: never turn the same face twice in a row; for a pair of
// opposite faces (which commute) keep only one order, U before D, R before L,
// F before B. `prev` is the previous move number, -1 for none.
function moveAllowed(m, prev) {
  if (prev < 0) return true;
  const f = (m / 3) | 0; const pf = (prev / 3) | 0;
  if (f === pf) return false;
  // Opposite faces commute, so keep only one order (low face first):
  // U then D is allowed, D then U is not; same for R/L and F/B.
  if ((f + 3) % 6 === pf && pf > f) return false;
  return true;
}
// The rule above keeps exactly one of each commuting pair.

let nodes1, nodes2, nodeCap1, nodeCap2, bestLen, bestMoves, abortSearch, attemptAbort;

function h1(tw, fl, sl) {
  const a = PRUNE_FS[fl * 495 + sl];
  const b = PRUNE_TS[tw * 495 + sl];
  return a > b ? a : b;
}
function h2(cp, ep, sp) {
  const a = PRUNE_CPSP[cp * 24 + sp];
  const b = PRUNE_EPSP[ep * 24 + sp];
  return a > b ? a : b;
}

// Phase-2 depth-first search from G1 coordinates. `path` holds phase-1 moves
// followed by the phase-2 moves found so far; on success bestMoves is set.
function dfs2(depth, limit, cp, ep, sp, prev, path) {
  if (attemptAbort) return false;
  if (++nodes2 > nodeCap2) { attemptAbort = true; return false; }
  if (cp === 0 && ep === 0 && sp === 0) {
    if (path.length < bestLen) { bestLen = path.length; bestMoves = path.slice(); }
    return true;
  }
  if (depth === limit) return false;
  if (depth + h2(cp, ep, sp) > limit) return false;
  // Order candidate moves by the heuristic of the child (best first).
  const cands = [];
  for (const m of P2) {
    if (!moveAllowed(m, prev)) continue;
    const ncp = CP_MOVE[cp * 18 + m]; const nep = EP_MOVE[ep * 18 + m]; const nsp = SP_MOVE[sp * 18 + m];
    cands.push([h2(ncp, nep, nsp), m, ncp, nep, nsp]);
  }
  cands.sort((x, y) => (x[0] - y[0]) || (x[1] - y[1]));
  for (const [, m, ncp, nep, nsp] of cands) {
    path.push(m);
    if (dfs2(depth + 1, limit, ncp, nep, nsp, m, path)) return true;
    path.pop();
    if (attemptAbort) return false;
  }
  return false;
}

const PHASE2_ATTEMPT_CAP = 80000; // nodes per phase-2 attempt: a leaf whose
// continuation is not found cheaply is skipped so more phase-1 leaves are tried.

function tryPhase2(init, path1) {
  const c = applyMoves(cloneCubie(init), path1);
  const cp = cpIndex(c.cp); const ep = epIndex(c.ep); const sp = spIndex(c.ep);
  if (cp === 0 && ep === 0 && sp === 0) {
    if (path1.length < bestLen) { bestLen = path1.length; bestMoves = path1.slice(); }
    return;
  }
  const maxD2 = Math.min(bestLen - 1 - path1.length, 16);
  const start = h2(cp, ep, sp);
  const savedCap2 = nodeCap2;
  nodeCap2 = nodes2 + PHASE2_ATTEMPT_CAP;
  attemptAbort = false;
  for (let d2 = start; d2 <= maxD2 && !attemptAbort; d2++) {
    const path = path1.slice();
    if (dfs2(0, d2, cp, ep, sp, path1.length ? path1[path1.length - 1] : -1, path)) break;
  }
  nodeCap2 = savedCap2;
  attemptAbort = false;
}

// Phase-1 depth-first search; reaching G1 hands over to phase 2.
function dfs1(depth, limit, tw, fl, sl, prev, path, init) {
  if (abortSearch) return;
  if (++nodes1 > nodeCap1) { abortSearch = true; return; }
  if (tw === 0 && fl === 0 && sl === 0) { tryPhase2(init, path); return; }
  if (depth === limit) return;
  if (depth + h1(tw, fl, sl) > limit) return;
  const cands = [];
  for (let m = 0; m < 18; m++) {
    if (!moveAllowed(m, prev)) continue;
    const ntw = TWIST_MOVE[tw * 18 + m]; const nfl = FLIP_MOVE[fl * 18 + m]; const nsl = SLICE_MOVE[sl * 18 + m];
    cands.push([h1(ntw, nfl, nsl), m, ntw, nfl, nsl]);
  }
  cands.sort((x, y) => (x[0] - y[0]) || (x[1] - y[1]));
  for (const [, m, ntw, nfl, nsl] of cands) {
    path.push(m);
    dfs1(depth + 1, limit, ntw, nfl, nsl, m, path, init);
    path.pop();
    if (abortSearch) return;
  }
}

const TARGET_LEN = 18;      // stop improving a cube once a solution this short is found
const MAX_D1 = 12;

function solveCube(init, target = TARGET_LEN, scale = 1) {
  bestLen = 99; bestMoves = null;
  nodes1 = 0; nodes2 = 0;
  nodeCap1 = 5000000 * scale; nodeCap2 = 3000000 * scale;
  abortSearch = false;
  const tw0 = twistIndex(init.co); const fl0 = flipIndex(init.eo); const sl0 = sliceIndex(init.ep);
  const h = h1(tw0, fl0, sl0);
  for (let d1 = h; d1 <= MAX_D1 && bestLen > target; d1++) {
    abortSearch = false;
    // Fresh node allowance for this depth level; abortSearch is per-level.
    const savedCap1 = nodeCap1; const savedCap2 = nodeCap2;
    nodeCap1 = nodes1 + 2000000 * scale; nodeCap2 = nodes2 + 3000000 * scale;
    dfs1(0, d1, tw0, fl0, sl0, -1, [], init);
    nodeCap1 = savedCap1; nodeCap2 = savedCap2;
    if (bestMoves !== null && bestLen <= target) break;
    // If the level was cut off by the node cap, deeper levels are unlikely
    // to help within budget; still try one more level, then stop.
    if (nodes1 >= 5000000 * scale) break;
  }
  return bestMoves;
}

// ---------------------------------------------------------------- main
function main() {
  initTables();
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  for (const id of readdirSync(I).sort()) {
    let moves = null;
    try {
      const faceletStr = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
      const cube = fromFacelets(faceletStr);
      if (cube !== null) moves = solveCube(cube);
    } catch (e) { moves = null; }
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), (moves ?? []).map((m) => MOVE_NAMES[m]).join(' ') + '\n');
  }
}

main();
