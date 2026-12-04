import fs from 'node:fs';
import path from 'node:path';

const IN = process.argv[2] || '/input';
const OUT = process.argv[3] || '/output';

function parsePuzzle(text) {
  const rawLines = text.split(/\r?\n/);
  let idx = 0;
  let W = 0;
  let H = 0;
  while (idx < rawLines.length) {
    const t = rawLines[idx].trim();
    idx++;
    if (!t) continue;
    const p = t.split(/\s+/).map(Number);
    if (p.length >= 2) {
      W = p[0];
      H = p[1];
      break;
    }
  }
  const clueLines = [];
  while (idx < rawLines.length && clueLines.length < H + W) {
    const t = rawLines[idx].trim();
    idx++;
    if (t === '') continue;
    clueLines.push(t);
  }
  const parseClue = (s) => {
    const a = s.split(/\s+/).filter(Boolean).map(Number);
    if (a.length === 1 && a[0] === 0) return [];
    return a.filter((x) => x > 0);
  };
  const rows = [];
  for (let i = 0; i < H; i++) rows.push(parseClue(clueLines[i] || '0'));
  const cols = [];
  for (let i = 0; i < W; i++) cols.push(parseClue(clueLines[H + i] || '0'));
  return { W, H, rows, cols };
}

// Complete line solver: forward/backward DP over the block automaton.
// Returns an Int8Array of forced values (-1 = free, 0 = empty, 1 = filled),
// or null when the line has no completion consistent with its fixed cells.
// Automata are cached per clue and DP buffers are reused, since propagation
// calls this for the same lines many times.
const automatonCache = new Map();
const scratchF = [];
const scratchB = [];

function automatonFor(blocks) {
  const key = blocks.join(',');
  const hit = automatonCache.get(key);
  if (hit) return hit;
  const k = blocks.length;
  const states = [];
  const index = new Map();
  const add = (j, r) => {
    const skey = j * 128 + r;
    if (!index.has(skey)) {
      index.set(skey, states.length);
      states.push([j, r]);
    }
    return index.get(skey);
  };
  for (let j = 0; j <= k; j++) add(j, 0);
  for (let j = 0; j < k; j++) for (let r = 1; r <= blocks[j]; r++) add(j, r);
  const S = states.length;
  const transE = new Int32Array(S).fill(-1);
  const transF = new Int32Array(S).fill(-1);
  const accept = new Uint8Array(S);
  for (let s = 0; s < S; s++) {
    const [j, r] = states[s];
    if (r === 0) {
      transE[s] = index.get(j * 128 + 0);
      if (j < k) transF[s] = index.get(j * 128 + 1);
    } else if (r < blocks[j]) {
      transF[s] = index.get(j * 128 + r + 1);
    } else {
      transE[s] = index.get((j + 1) * 128 + 0);
    }
  }
  accept[index.get(k * 128 + 0)] = 1;
  if (k > 0) accept[index.get((k - 1) * 128 + blocks[k - 1])] = 1;
  const revE = Array.from({ length: S }, () => []);
  const revF = Array.from({ length: S }, () => []);
  const acceptList = [];
  for (let s = 0; s < S; s++) {
    if (transE[s] >= 0) revE[transE[s]].push(s);
    if (transF[s] >= 0) revF[transF[s]].push(s);
    if (accept[s]) acceptList.push(s);
  }
  const auto = { S, transE, transF, accept, start: index.get(0), revE, revF, acceptList };
  automatonCache.set(key, auto);
  return auto;
}

function lineForced(cells, blocks) {
  const n = cells.length;
  const { S, transE, transF, start, revE, revF, acceptList } = automatonFor(blocks);
  const Flist = new Array(n + 1);
  const Blist = new Array(n + 1);
  const stamp = new Int32Array(S);
  Flist[0] = [start];
  for (let i = 0; i < n; i++) {
    const c = cells[i];
    const next = [];
    const mark = i + 1;
    for (const s of Flist[i]) {
      if (c !== 1) {
        const ns = transE[s];
        if (ns >= 0 && stamp[ns] !== mark) {
          stamp[ns] = mark;
          next.push(ns);
        }
      }
      if (c !== 0) {
        const ns = transF[s];
        if (ns >= 0 && stamp[ns] !== mark) {
          stamp[ns] = mark;
          next.push(ns);
        }
      }
    }
    if (!next.length) return null;
    Flist[i + 1] = next;
  }
  Blist[n] = acceptList.slice();
  const bstamp = new Int32Array(S);
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i];
    const cur = [];
    const mark = i + 1;
    for (const ns of Blist[i + 1]) {
      if (c !== 1) {
        for (const s of revE[ns]) {
          if (bstamp[s] !== mark) {
            bstamp[s] = mark;
            cur.push(s);
          }
        }
      }
      if (c !== 0) {
        for (const s of revF[ns]) {
          if (bstamp[s] !== mark) {
            bstamp[s] = mark;
            cur.push(s);
          }
        }
      }
    }
    if (!cur.length) return null;
    Blist[i] = cur;
  }
  const forced = new Int8Array(n).fill(-1);
  const inB = new Int32Array(S);
  const inBn = new Int32Array(S);
  for (let i = 0; i < n; i++) {
    const mark = i + 1;
    for (const s of Blist[i]) inB[s] = mark;
    for (const s of Blist[i + 1]) inBn[s] = mark;
    const c = cells[i];
    let can0 = 0;
    let can1 = 0;
    for (const s of Flist[i]) {
      if (inB[s] !== mark) continue;
      if (c !== 1) {
        const ns = transE[s];
        if (ns >= 0 && inBn[ns] === mark) can0 = 1;
      }
      if (c !== 0) {
        const ns = transF[s];
        if (ns >= 0 && inBn[ns] === mark) can1 = 1;
      }
    }
    if (!can0 && !can1) return null;
    forced[i] = can0 && can1 ? -1 : can1 ? 1 : 0;
  }
  return forced;
}

// Number of completions of a line consistent with its fixed cells, capped.
function lineCount(cells, blocks, cap) {
  const n = cells.length;
  const { S, transE, transF, accept, start } = automatonFor(blocks);
  let next = new Float64Array(S);
  for (let s = 0; s < S; s++) next[s] = accept[s] ? 1 : 0;
  for (let i = n - 1; i >= 0; i--) {
    const cur = new Float64Array(S);
    const c = cells[i];
    for (let s = 0; s < S; s++) {
      let sum = 0;
      if (c !== 1 && transE[s] >= 0) sum += next[transE[s]];
      if (c !== 0 && transF[s] >= 0) sum += next[transF[s]];
      cur[s] = sum > cap ? cap : sum;
    }
    next = cur;
  }
  return next[start];
}

// All completions of a line consistent with its fixed cells, up to cap.
function linePlacements(cells, blocks, cap) {
  const n = cells.length;
  const { S, transE, transF, accept, start } = automatonFor(blocks);
  const B = [];
  for (let i = 0; i <= n; i++) B.push(new Uint8Array(S));
  for (let s = 0; s < S; s++) B[n][s] = accept[s];
  for (let i = n - 1; i >= 0; i--) {
    const c = cells[i];
    for (let s = 0; s < S; s++) {
      let ok = 0;
      if (c !== 1 && transE[s] >= 0 && B[i + 1][transE[s]]) ok = 1;
      if (c !== 0 && transF[s] >= 0 && B[i + 1][transF[s]]) ok = 1;
      B[i][s] = ok;
    }
  }
  const out = [];
  const cur = new Int8Array(n);
  function gen(i, s) {
    if (out.length >= cap) return;
    if (i === n) {
      if (accept[s]) out.push(cur.slice());
      return;
    }
    const c = cells[i];
    if (c !== 1 && transE[s] >= 0 && B[i + 1][transE[s]]) {
      cur[i] = 0;
      gen(i + 1, transE[s]);
    }
    if (out.length >= cap) return;
    if (c !== 0 && transF[s] >= 0 && B[i + 1][transF[s]]) {
      cur[i] = 1;
      gen(i + 1, transF[s]);
    }
  }
  gen(0, start);
  return out;
}

// Constraint propagation to a fixpoint, seeded with the given lines
// (line ids: row r -> r, column c -> H + c). Returns false on contradiction.
function propagate(grid, P, seeds) {
  const { W, H, rows, cols } = P;
  const total = H + W;
  const inq = new Uint8Array(total);
  const q = [];
  const push = (x) => {
    if (!inq[x]) {
      inq[x] = 1;
      q.push(x);
    }
  };
  for (const s of seeds) push(s);
  const cells = new Int8Array(Math.max(W, H));
  let head = 0;
  while (head < q.length) {
    const line = q[head++];
    inq[line] = 0;
    if (line < H) {
      const r = line;
      for (let c = 0; c < W; c++) cells[c] = grid[r * W + c];
      const f = lineForced(cells.subarray(0, W), rows[r]);
      if (!f) return false;
      for (let c = 0; c < W; c++) {
        if (f[c] === -1) continue;
        const cur = grid[r * W + c];
        if (cur === -1) {
          grid[r * W + c] = f[c];
          push(H + c);
        } else if (cur !== f[c]) return false;
      }
    } else {
      const c = line - H;
      for (let r = 0; r < H; r++) cells[r] = grid[r * W + c];
      const f = lineForced(cells.subarray(0, H), cols[c]);
      if (!f) return false;
      for (let r = 0; r < H; r++) {
        if (f[r] === -1) continue;
        const cur = grid[r * W + c];
        if (cur === -1) {
          grid[r * W + c] = f[r];
          push(r);
        } else if (cur !== f[r]) return false;
      }
    }
  }
  return true;
}

function countUnknown(grid) {
  let n = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) n++;
  return n;
}

function runsOf(arr) {
  const res = [];
  let run = 0;
  for (const v of arr) {
    if (v === 1) run++;
    else {
      if (run) res.push(run);
      run = 0;
    }
  }
  if (run) res.push(run);
  return res;
}

function eqArr(a, b) {
  if (a.length !== b.length) return false;
  for (let i = 0; i < a.length; i++) if (a[i] !== b[i]) return false;
  return true;
}

function verify(grid, P) {
  const { W, H, rows, cols } = P;
  for (let i = 0; i < grid.length; i++) if (grid[i] === -1) return false;
  for (let r = 0; r < H; r++) {
    const row = [];
    for (let c = 0; c < W; c++) row.push(grid[r * W + c]);
    if (!eqArr(runsOf(row), rows[r])) return false;
  }
  for (let c = 0; c < W; c++) {
    const col = [];
    for (let r = 0; r < H; r++) col.push(grid[r * W + c]);
    if (!eqArr(runsOf(col), cols[c])) return false;
  }
  return true;
}

// Depth-first search over a propagation fixpoint. Branching picks the line
// with the fewest unknown cells and tries its first unknown cell, value
// order by the line's remaining fill density. Work is bounded by a node
// budget (never by the clock), so runs are deterministic.
function solvePuzzle(P, budget) {
  const { W, H } = P;
  const root = new Int8Array(W * H).fill(-1);
  const all = [];
  for (let i = 0; i < H + W; i++) all.push(i);
  if (!propagate(root, P, all)) {
    return { grid: root, solved: false, nodes: 0, exhausted: false };
  }
  let best = root.slice();
  let bestUnknown = countUnknown(root);
  const state = { nodes: 0, budget, exhausted: false };

  function dfs(grid) {
    if (state.exhausted) return null;
    state.nodes++;
    if (state.nodes > state.budget) {
      state.exhausted = true;
      return null;
    }
    const rowU = new Int32Array(H);
    const colU = new Int32Array(W);
    let totalUnknown = 0;
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (grid[r * W + c] === -1) {
          rowU[r]++;
          colU[c]++;
          totalUnknown++;
        }
      }
    }
    if (totalUnknown < bestUnknown) {
      bestUnknown = totalUnknown;
      best = grid.slice();
    }
    if (totalUnknown === 0) return verify(grid, P) ? grid : null;

    // Branch over the completions of the line with the fewest of them.
    // Assigning a whole line at once prunes far more than a single cell.
    {
      let bestLine = -1;
      let bestCount = Infinity;
      const cellsTmp = new Int8Array(Math.max(W, H));
      const candLines = [];
      for (let r = 0; r < H; r++) if (rowU[r]) candLines.push([rowU[r], r]);
      for (let c = 0; c < W; c++) if (colU[c]) candLines.push([colU[c], H + c]);
      candLines.sort((a, b) => a[0] - b[0] || a[1] - b[1]);
      for (const [, line] of candLines.slice(0, 6)) {
        let cnt;
        if (line < H) {
          for (let c = 0; c < W; c++) cellsTmp[c] = grid[line * W + c];
          cnt = lineCount(cellsTmp.subarray(0, W), P.rows[line], 65);
        } else {
          const c = line - H;
          for (let r = 0; r < H; r++) cellsTmp[r] = grid[r * W + c];
          cnt = lineCount(cellsTmp.subarray(0, H), P.cols[c], 65);
        }
        if (cnt < bestCount) {
          bestCount = cnt;
          bestLine = line;
        }
      }
      if (bestLine >= 0 && bestCount <= 64) {
        const isRow = bestLine < H;
        const idx = isRow ? bestLine : bestLine - H;
        const len = isRow ? W : H;
        const blocks = isRow ? P.rows[idx] : P.cols[idx];
        for (let i = 0; i < len; i++) cellsTmp[i] = isRow ? grid[idx * W + i] : grid[i * W + idx];
        const placements = linePlacements(cellsTmp.subarray(0, len), blocks, 64);
        const tried = [];
        for (const pl of placements) {
          state.nodes++;
          if (state.nodes > state.budget) {
            state.exhausted = true;
            return null;
          }
          const g = grid.slice();
          const seeds = [bestLine];
          for (let i = 0; i < len; i++) {
            const cell = isRow ? idx * W + i : i * W + idx;
            if (g[cell] === -1) {
              g[cell] = pl[i];
              seeds.push(isRow ? H + i : i);
            }
          }
          if (propagate(g, P, seeds)) tried.push({ g, u: countUnknown(g) });
        }
        tried.sort((a, b) => a.u - b.u);
        for (const t of tried) {
          const res = dfs(t.g);
          if (res) return res;
          if (state.exhausted) return null;
        }
        return null;
      }
    }

    // Unknown cells split into independent components in the row/column
    // bipartite graph (components share no row or column, so they never
    // interact). Branch only inside the smallest component, probing its
    // most constrained cells both ways: a contradiction on one side forces
    // the other, otherwise the cell whose weaker side forces most wins.
    const rowCells = Array.from({ length: H }, () => []);
    const colCells = Array.from({ length: W }, () => []);
    for (let r = 0; r < H; r++) {
      for (let c = 0; c < W; c++) {
        if (grid[r * W + c] === -1) {
          rowCells[r].push(c);
          colCells[c].push(r);
        }
      }
    }
    const seenRow = new Uint8Array(H);
    const seenCol = new Uint8Array(W);
    let compCells = null;
    for (let r0 = 0; r0 < H; r0++) {
      if (!rowCells[r0].length || seenRow[r0]) continue;
      const cells = [];
      const stack = [r0];
      seenRow[r0] = 1;
      while (stack.length) {
        const node = stack.pop();
        if (node < H) {
          for (const c of rowCells[node]) {
            cells.push(node * W + c);
            if (!seenCol[c]) {
              seenCol[c] = 1;
              stack.push(H + c);
            }
          }
        } else {
          const c = node - H;
          for (const r of colCells[c]) {
            if (!seenRow[r]) {
              seenRow[r] = 1;
              stack.push(r);
            }
          }
        }
      }
      if (!compCells || cells.length < compCells.length) compCells = cells;
    }
    const cand = compCells
      .slice()
      .sort((a, b) => {
        const ra = Math.floor(a / W);
        const ca = a % W;
        const rb = Math.floor(b / W);
        const cb = b % W;
        return rowU[ra] + colU[ca] - (rowU[rb] + colU[cb]) || a - b;
      })
      .slice(0, 16);
    let bestCell = cand[0];
    let bestOrder = [1, 0];
    let bestScore = -1;
    for (const cell of cand) {
      const r = Math.floor(cell / W);
      const c = cell % W;
      const results = [];
      for (const v of [0, 1]) {
        state.nodes++;
        if (state.nodes > state.budget) {
          state.exhausted = true;
          return null;
        }
        const g = grid.slice();
        g[cell] = v;
        const ok = propagate(g, P, [r, H + c]);
        results.push({ ok, g, u: ok ? countUnknown(g) : Infinity });
      }
      const [a, b] = results;
      if (!a.ok && !b.ok) return null;
      if (!a.ok || !b.ok) return dfs(a.ok ? a.g : b.g);
      const f0 = totalUnknown - a.u;
      const f1 = totalUnknown - b.u;
      const score = Math.min(f0, f1) * 100000 + f0 + f1;
      if (score > bestScore) {
        bestScore = score;
        bestCell = cell;
        bestOrder = f1 >= f0 ? [1, 0] : [0, 1];
      }
    }
    const r = Math.floor(bestCell / W);
    const c = bestCell % W;
    for (const v of bestOrder) {
      const g = grid.slice();
      g[bestCell] = v;
      if (propagate(g, P, [r, H + c])) {
        const res = dfs(g);
        if (res) return res;
        if (state.exhausted) return null;
      }
    }
    return null;
  }

  const res = dfs(root);
  if (res) return { grid: res, solved: true, nodes: state.nodes, exhausted: false };
  return { grid: best, solved: false, nodes: state.nodes, exhausted: state.exhausted };
}

// Deterministic simulated annealing fallback for puzzles where propagation
// locks almost nothing (density near one half). Cost is the sum over all
// lines of the run-length mismatch against the clue; cost zero is exactly
// a solution. Randomness comes from a seeded generator and the work budget
// is an iteration count, so runs stay deterministic.
function localSearch(P, totalIters) {
  const { W, H, rows, cols } = P;
  const N = W * H;
  let seed = 2166136261;
  const mix = (x) => {
    seed ^= x + 0x9e3779b9;
    seed = Math.imul(seed, 16777619) >>> 0;
  };
  mix(W);
  mix(H);
  for (const b of rows) for (const x of b) mix(x);
  for (const b of cols) for (const x of b) mix(x);
  let a = seed >>> 0;
  const rng = () => {
    a = (a + 0x6d2b79f5) >>> 0;
    let t = a;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const density = rows.flat().reduce((x, y) => x + y, 0) / N;

  function rowCost(grid, r) {
    const blocks = rows[r];
    let cost = 0;
    let run = 0;
    let bi = 0;
    for (let c = 0; c < W; c++) {
      if (grid[r * W + c] === 1) run++;
      else if (run > 0) {
        cost += Math.abs(run - (blocks[bi] || 0));
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      cost += Math.abs(run - (blocks[bi] || 0));
      bi++;
    }
    for (; bi < blocks.length; bi++) cost += blocks[bi];
    return cost;
  }
  function colCost(grid, c) {
    const blocks = cols[c];
    let cost = 0;
    let run = 0;
    let bi = 0;
    for (let r = 0; r < H; r++) {
      if (grid[r * W + c] === 1) run++;
      else if (run > 0) {
        cost += Math.abs(run - (blocks[bi] || 0));
        bi++;
        run = 0;
      }
    }
    if (run > 0) {
      cost += Math.abs(run - (blocks[bi] || 0));
      bi++;
    }
    for (; bi < blocks.length; bi++) cost += blocks[bi];
    return cost;
  }

  function sampleRow(grid, r) {
    const blocks = rows[r];
    const { S, transE, transF, start, revE, revF, acceptList } = automatonFor(blocks);
    const Blist = new Array(W + 1);
    Blist[W] = acceptList.slice();
    const bstamp = new Int32Array(S);
    for (let i = W - 1; i >= 0; i--) {
      const cur = [];
      const mark = i + 1;
      for (const ns of Blist[i + 1]) {
        for (const s of revE[ns]) if (bstamp[s] !== mark) { bstamp[s] = mark; cur.push(s); }
        for (const s of revF[ns]) if (bstamp[s] !== mark) { bstamp[s] = mark; cur.push(s); }
      }
      Blist[i] = cur;
    }
    const inBn = new Int32Array(S);
    let s = start;
    for (let i = 0; i < W; i++) {
      for (const x of Blist[i + 1]) inBn[x] = i + 1;
      const can0 = transE[s] >= 0 && inBn[transE[s]] === i + 1;
      const can1 = transF[s] >= 0 && inBn[transF[s]] === i + 1;
      let v;
      if (can0 && can1) v = rng() < density ? 1 : 0;
      else v = can1 ? 1 : 0;
      grid[r * W + i] = v;
      s = v === 1 ? transF[s] : transE[s];
    }
  }

  let bestGrid = null;
  let bestTotal = Infinity;
  const restarts = 4;
  const itersPer = Math.floor(totalIters / restarts);
  for (let restart = 0; restart < restarts; restart++) {
    const grid = new Int8Array(N);
    for (let r = 0; r < H; r++) sampleRow(grid, r);
    const rc = new Int32Array(H);
    const cc = new Int32Array(W);
    let total = 0;
    for (let r = 0; r < H; r++) {
      rc[r] = rowCost(grid, r);
      total += rc[r];
    }
    for (let c = 0; c < W; c++) {
      cc[c] = colCost(grid, c);
      total += cc[c];
    }
    if (total < bestTotal) {
      bestTotal = total;
      bestGrid = grid.slice();
    }
    for (let iter = 0; iter < itersPer && total > 0; iter++) {
      const T = 2.5 * Math.pow(0.02 / 2.5, iter / itersPer);
      let cell = Math.floor(rng() * N);
      for (let t = 0; t < 4; t++) {
        const rr = Math.floor(cell / W);
        const cc2 = cell % W;
        if (rc[rr] > 0 || cc[cc2] > 0) break;
        cell = Math.floor(rng() * N);
      }
      const r = Math.floor(cell / W);
      const c = cell % W;
      grid[cell] ^= 1;
      const nrc = rowCost(grid, r);
      const ncc = colCost(grid, c);
      const delta = nrc + ncc - rc[r] - cc[c];
      if (delta <= 0 || rng() < Math.exp(-delta / T)) {
        rc[r] = nrc;
        cc[c] = ncc;
        total += delta;
        if (total < bestTotal) {
          bestTotal = total;
          bestGrid = grid.slice();
        }
      } else {
        grid[cell] ^= 1;
      }
    }
    if (bestTotal === 0) break;
  }
  return { grid: bestGrid, solved: bestTotal === 0 && verify(bestGrid, P) };
}

function main() {
  let ids = [];
  try {
    ids = fs
      .readdirSync(IN, { withFileTypes: true })
      .filter((d) => d.isDirectory())
      .map((d) => d.name)
      .sort();
  } catch (e) {
    ids = [];
  }
  const items = [];
  for (const id of ids) {
    const pfile = path.join(IN, id, 'puzzle.txt');
    let text;
    try {
      text = fs.readFileSync(pfile, 'utf8');
    } catch (e) {
      continue;
    }
    items.push({ id, P: parsePuzzle(text) });
  }
  // Smallest puzzles first, so easy instances are banked before the large
  // ones spend their budgets; output files are per instance either way.
  items.sort((a, b) => a.P.W * a.P.H - b.P.W * b.P.H || (a.id < b.id ? -1 : 1));
  for (const { id, P } of items) {
    const big = P.W * P.H > 1600;
    let out = solvePuzzle(P, big ? 800 : 6000);
    if (!out.solved && !big) {
      const retry = solvePuzzle(P, 40000);
      if (retry.solved || countUnknown(retry.grid) < countUnknown(out.grid)) out = retry;
    }
    if (!out.solved) {
      const sa = localSearch(P, big ? 1600000 : 200000);
      if (sa.solved) out = sa;
    }
    const g = out.grid;
    let s = '';
    for (let r = 0; r < P.H; r++) {
      let line = '';
      for (let c = 0; c < P.W; c++) line += g[r * P.W + c] === 1 ? '#' : '.';
      s += line + '\n';
    }
    fs.mkdirSync(path.join(OUT, id), { recursive: true });
    fs.writeFileSync(path.join(OUT, id, 'solution.txt'), s);
  }
}

main();
