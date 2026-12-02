// Nonogram solver: a CDCL SAT solver built from first principles, with the
// exact line DP as its theory propagator.
//
// Variables are the cells (one Boolean per cell: filled or empty). The solver
// is a DPLL/CDCL engine over those variables:
//
//  * Unit propagation runs over a learned-clause database with two watched
//    literals per clause.
//  * Theory propagation runs the exact line solver (a forward/backward
//    dynamic program over a clue's block placements) to a fixed point over
//    the rows and columns whose cells changed. A line that forces a cell
//    records the line's pre-solve assignment as the reason (a packed
//    snapshot); a line with no placement left reports a theory conflict
//    whose reason is the line's assigned cells.
//  * Conflicts are analysed to the first unique implication point (1-UIP)
//    over the implication graph, where a propagated literal's reason clause
//    is its theory snapshot (or its clause). The learned clause is added to
//    the database and the search backjumps to the clause's second-highest
//    level.
//  * Decisions are placement-guided: the line with the fewest consistent
//    placements (counted by a capped counting DP and cached per line) is
//    the most constrained, and inside it the unknown cell whose fill
//    fraction over the line's placements is nearest to one half splits the
//    placements most evenly; the majority value is tried first.
//  * Theory propagation is gated by the same placement counts: a line with
//    far more placements than the gate cannot force a cell, so the exact
//    solve is skipped there until the line tightens. Before the search
//    declares a puzzle solved, every line is checked with the gate lifted.
//  * Conflicts are analysed to the first unique implication point (1-UIP)
//    over the implication graph, where a propagated literal's reason clause
//    is its theory snapshot (or its clause). The learned clause is added to
//    the database and the search backjumps to the clause's second-highest
//    level. Learned clauses longer than two literals are periodically
//    thinned by activity, never deleting a clause that reasons a literal
//    on the trail. Restarts follow the Luby sequence over conflict counts.
//  * Before the search, a bounded failed-literal probing pass runs on a
//    copy of the grid: trials run on copies, a contradiction proves the
//    opposite value, and a cell is only re-probed when its row or column
//    changed. The cells it settles are applied to the trail at level 0.
//
// Determinism: every budget is counted in work units, never in wall-clock
// time, and every tie is broken by the lowest index, so two runs of the
// program on one set write the same bytes. No randomness, no clock reads.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const UNKNOWN = -1;
const EMPTY = 0;
const FILLED = 1;

const DEBUG = process.env.MAKEFUN_DEBUG === '1';
function debug(...args: unknown[]): void {
  if (DEBUG) console.error(...args);
}

interface Puzzle {
  width: number;
  height: number;
  rows: number[][];
  cols: number[][];
}

function parsePuzzle(text: string): Puzzle {
  const lines = text.split('\n');
  const [width, height] = lines[0]!.trim().split(/\s+/).map(Number);
  const clue = (l: string | undefined): number[] => {
    const t = (l ?? '').trim();
    if (t === '' || t === '0') return [];
    return t.split(/\s+/).map(Number);
  };
  const rows: number[][] = [];
  const cols: number[][] = [];
  for (let y = 0; y < height; y++) rows.push(clue(lines[1 + y]));
  for (let x = 0; x < width; x++) cols.push(clue(lines[1 + height + x]));
  return { width, height, rows, cols };
}

/**
 * Exact line solver with reusable scratch buffers. solve() writes the cells
 * forced by the clue into `cells` (in place) and returns how many cells it
 * settled, or -1 when no placement fits. The settled cells' positions are
 * left in changedIdx (count in changedCount).
 */
class LineSolver {
  private fwd: Uint8Array;
  private bwd: Uint8Array;
  private emptyPref: Int32Array;
  private filledPref: Int32Array;
  private fillMark: Int32Array;
  private canEmpty: Uint8Array;
  changedIdx: Int32Array;
  changedCount = 0;
  private cnt: Int32Array;
  private fCount: Float64Array;
  private bCount: Float64Array;
  private fillDiff: Float64Array;
  private frac: Float64Array;
  private logW: Float64Array;

  constructor(maxN: number, maxBlocks: number) {
    this.fwd = new Uint8Array((maxBlocks + 1) * (maxN + 1));
    this.bwd = new Uint8Array((maxBlocks + 1) * (maxN + 2));
    this.emptyPref = new Int32Array(maxN + 1);
    this.filledPref = new Int32Array(maxN + 1);
    this.fillMark = new Int32Array(maxN + 1);
    this.canEmpty = new Uint8Array(maxN);
    this.changedIdx = new Int32Array(maxN);
    this.cnt = new Int32Array((maxBlocks + 1) * (maxN + 1));
    this.fCount = new Float64Array((maxBlocks + 1) * (maxN + 1));
    this.bCount = new Float64Array((maxBlocks + 1) * (maxN + 2));
    this.fillDiff = new Float64Array(maxN + 1);
    this.frac = new Float64Array(maxN);
    this.logW = new Float64Array(maxN + 1);
  }

  /** Fill the fwd/bwd feasibility tables; false when no placement fits. */
  private tables(cells: Int8Array, n: number, clue: number[]): boolean {
    const m = clue.length;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const emptyPref = this.emptyPref;
    const filledPref = this.filledPref;
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
    }

    // fwd[k][i]: first k blocks fit in cells [0..i).
    const W = n + 1;
    for (let i = 0; i <= n; i++) fwd[i] = filledPref[i] === 0 ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      const len = clue[k - 1]!;
      const row = k * W;
      const prev = (k - 1) * W;
      fwd[row] = 0;
      for (let i = 1; i <= n; i++) {
        let ok = 0;
        if (fwd[row + i - 1] === 1 && cells[i - 1] !== FILLED) ok = 1;
        else {
          const s = i - len;
          if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
            if (s === 0) {
              if (fwd[prev] === 1) ok = 1;
            } else if (cells[s - 1] !== FILLED && fwd[prev + s - 1] === 1) ok = 1;
          }
        }
        fwd[row + i] = ok;
      }
    }
    if (fwd[m * W + n] !== 1) return false;

    // bwd[k][i]: blocks k..m-1 fit in cells [i..n).
    const W2 = n + 2;
    for (let i = 0; i <= n; i++) bwd[m * W2 + i] = filledPref[n] - filledPref[i] === 0 ? 1 : 0;
    for (let k = 0; k <= m; k++) bwd[k * W2 + n] = k === m ? 1 : 0;
    for (let k = m - 1; k >= 0; k--) {
      const len = clue[k]!;
      const row = k * W2;
      const next = (k + 1) * W2;
      for (let i = n - 1; i >= 0; i--) {
        let ok = 0;
        if (cells[i] !== FILLED && bwd[row + i + 1] === 1) ok = 1;
        else {
          const e = i + len;
          if (e <= n && emptyPref[e] - emptyPref[i] === 0) {
            if (e === n) {
              if (bwd[next + n] === 1) ok = 1;
            } else if (cells[e] !== FILLED && bwd[next + e + 1] === 1) ok = 1;
          }
        }
        bwd[row + i] = ok;
      }
    }
    return true;
  }

  solve(cells: Int8Array, n: number, clue: number[]): number {
    const m = clue.length;
    const fwd = this.fwd;
    const bwd = this.bwd;
    const emptyPref = this.emptyPref;
    const fillMark = this.fillMark;
    const canEmpty = this.canEmpty;
    if (!this.tables(cells, n, clue)) return -1;
    const W = n + 1;
    const W2 = n + 2;

    // A cell can be empty when some split of the blocks leaves it out.
    for (let j = 0; j < n; j++) {
      if (cells[j] === FILLED) {
        canEmpty[j] = 0;
        continue;
      }
      let e = 0;
      for (let k = 0; k <= m; k++) {
        if (fwd[k * W + j] === 1 && bwd[k * W2 + j + 1] === 1) {
          e = 1;
          break;
        }
      }
      canEmpty[j] = e;
    }

    // A cell can be filled when some block covers it; mark coverage with a
    // difference array so the scan stays linear in the line length.
    fillMark.fill(0, 0, n + 1);
    for (let k = 0; k < m; k++) {
      const len = clue[k]!;
      const frow = k * W;
      const brow = (k + 1) * W2;
      for (let s = 0; s + len <= n; s++) {
        const e = s + len;
        if (emptyPref[e] - emptyPref[s] !== 0) continue;
        if (s > 0 && cells[s - 1] === FILLED) continue;
        if (e < n && cells[e] === FILLED) continue;
        if (fwd[frow + (s === 0 ? 0 : s - 1)] !== 1) continue;
        if (bwd[brow + (e === n ? n : e + 1)] !== 1) continue;
        fillMark[s]++;
        fillMark[e]--;
      }
    }

    let changed = 0;
    let run = 0;
    for (let j = 0; j < n; j++) {
      run += fillMark[j];
      if (cells[j] !== UNKNOWN) continue;
      const f = run > 0;
      const e = canEmpty[j] === 1;
      if (f && !e) {
        cells[j] = FILLED;
        this.changedIdx[changed++] = j;
      } else if (e && !f) {
        cells[j] = EMPTY;
        this.changedIdx[changed++] = j;
      } else if (!f && !e) {
        return -1;
      }
    }
    this.changedCount = changed;
    return changed;
  }

  /**
   * Number of placements of the clue consistent with the cells, capped at
   * cap + 1. A line with more than cap placements is unconstrained for all
   * practical purposes: the exact line solve will force nothing there.
   */
  countPlacements(cells: Int8Array, n: number, clue: number[], cap: number): number {
    const m = clue.length;
    const { emptyPref, filledPref, cnt } = this;
    cnt.fill(0);
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
    }
    const W = n + 1;
    for (let i = 0; i <= n; i++) cnt[i] = filledPref[i] === 0 ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      const len = clue[k - 1]!;
      const row = k * W;
      const prev = (k - 1) * W;
      for (let i = 1; i <= n; i++) {
        let v = cells[i - 1] !== FILLED ? cnt[row + i - 1]! : 0;
        const s = i - len;
        if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          if (s === 0) v += cnt[prev]!;
          else if (cells[s - 1] !== FILLED) v += cnt[prev + s - 1]!;
        }
        cnt[row + i] = v > cap ? cap + 1 : v;
      }
    }
    return cnt[m * W + n]!;
  }

  /**
   * For every cell, the fraction of the line's placements (capped counts)
   * that fill it, in `frac` (length n), and the total placement count.
   * The fraction is 0 or 1 exactly when the line forces the cell; near 1/2
   * the cell splits the placements most evenly.
   */
  marginals(cells: Int8Array, n: number, clue: number[]): { total: number; frac: Float64Array } {
    const m = clue.length;
    const { emptyPref, filledPref, fCount, bCount, fillDiff, frac } = this;
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
    }
    const CAP = 1e9;
    const W = n + 1;
    const W2 = n + 2;
    // Forward counts: first k blocks in cells [0..i).
    for (let i = 0; i <= n; i++) fCount[i] = filledPref[i] === 0 ? 1 : 0;
    for (let k = 1; k <= m; k++) {
      const len = clue[k - 1]!;
      const row = k * W;
      const prev = (k - 1) * W;
      fCount[row] = 0;
      for (let i = 1; i <= n; i++) {
        let v = cells[i - 1] !== FILLED ? fCount[row + i - 1]! : 0;
        const s = i - len;
        if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          if (s === 0) v += fCount[prev]!;
          else if (cells[s - 1] !== FILLED) v += fCount[prev + s - 1]!;
        }
        fCount[row + i] = v > CAP ? CAP + 1 : v;
      }
    }
    const total = fCount[m * W + n]!;
    if (total === 0) {
      frac.fill(0, 0, n);
      return { total: 0, frac };
    }
    // Backward counts: blocks k..m-1 in cells [i..n).
    for (let i = 0; i <= n; i++) bCount[m * W2 + i] = filledPref[n] - filledPref[i] === 0 ? 1 : 0;
    for (let k = 0; k <= m; k++) bCount[k * W2 + n] = k === m ? 1 : 0;
    for (let k = m - 1; k >= 0; k--) {
      const len = clue[k]!;
      const row = k * W2;
      const next = (k + 1) * W2;
      for (let i = n - 1; i >= 0; i--) {
        let v = cells[i] !== FILLED ? bCount[row + i + 1]! : 0;
        const e = i + len;
        if (e <= n && emptyPref[e] - emptyPref[i] === 0) {
          if (e === n) v += bCount[next + n]!;
          else if (cells[e] !== FILLED) v += bCount[next + e + 1]!;
        }
        bCount[row + i] = v > CAP ? CAP + 1 : v;
      }
    }
    // For each block and each feasible start, add the number of placements
    // using it to the covered cells (difference array, then prefix sum).
    fillDiff.fill(0, 0, n + 1);
    for (let k = 0; k < m; k++) {
      const len = clue[k]!;
      const frow = k * W;
      const brow = (k + 1) * W2;
      for (let s = 0; s + len <= n; s++) {
        const e = s + len;
        if (emptyPref[e] - emptyPref[s] !== 0) continue;
        if (s > 0 && cells[s - 1] === FILLED) continue;
        if (e < n && cells[e] === FILLED) continue;
        const pre = fCount[frow + (s === 0 ? 0 : s - 1)]!;
        if (pre === 0) continue;
        const post = bCount[brow + (e === n ? n : e + 1)]!;
        if (post === 0) continue;
        const ways = Math.min(pre * post, CAP + 1);
        fillDiff[s]! += ways;
        fillDiff[e]! -= ways;
      }
    }
    let run = 0;
    for (let j = 0; j < n; j++) {
      run += fillDiff[j]!;
      frac[j] = Math.min(run / total, 1);
    }
    return { total, frac };
  }

  /**
   * Weighted version of marginals(): each placement's weight is the
   * product over its cells of w[j] when filled and (1 - w[j]) when empty,
   * where w[j] is the incoming belief that cell j is filled (from the
   * other factor in belief propagation). Assigned cells override w:
   * FILLED counts as weight 1, EMPTY as weight 0. The total weight is at
   * most 1 (a sum over a subset of all assignments), so plain float64
   * cannot overflow; a total under 1e-300 means the line nearly
   * contradicts the incoming beliefs, and the caller keeps its old
   * messages. Returns the same { total, frac } shape as marginals().
   */
  weightedMarginals(
    cells: Int8Array,
    n: number,
    clue: number[],
    w: Float64Array,
  ): { total: number; frac: Float64Array } {
    const m = clue.length;
    const { emptyPref, filledPref, fCount, bCount, fillDiff, frac, logW } = this;
    for (let i = 0; i < n; i++) {
      emptyPref[i + 1] = emptyPref[i] + (cells[i] === EMPTY ? 1 : 0);
      filledPref[i + 1] = filledPref[i] + (cells[i] === FILLED ? 1 : 0);
    }
    // Effective fill weight per cell, with assigned cells forced.
    logW[0] = 0;
    for (let j = 0; j < n; j++) {
      let wj = w[j]!;
      if (cells[j] === FILLED) wj = 1;
      else if (cells[j] === EMPTY) wj = 0;
      if (wj < 1e-9) wj = 1e-9;
      else if (wj > 1 - 1e-9) wj = 1 - 1e-9;
      logW[j + 1] = logW[j]! + Math.log(wj);
    }
    const wEff = (j: number): number => {
      if (cells[j] === FILLED) return 1;
      if (cells[j] === EMPTY) return 0;
      const v = w[j]!;
      return v < 1e-9 ? 1e-9 : v > 1 - 1e-9 ? 1 - 1e-9 : v;
    };
    const W = n + 1;
    const W2 = n + 2;
    // Forward weights: first k blocks in cells [0..i).
    fCount[0] = 1;
    for (let i = 1; i <= n; i++) {
      fCount[i] = cells[i - 1] === FILLED ? 0 : fCount[i - 1]! * (1 - wEff(i - 1));
    }
    for (let k = 1; k <= m; k++) {
      const len = clue[k - 1]!;
      const row = k * W;
      const prev = (k - 1) * W;
      fCount[row] = 0;
      for (let i = 1; i <= n; i++) {
        let v = cells[i - 1] !== FILLED ? fCount[row + i - 1]! * (1 - wEff(i - 1)) : 0;
        const s = i - len;
        if (s >= 0 && emptyPref[i] - emptyPref[s] === 0) {
          let pre = 0;
          if (s === 0) pre = fCount[prev]!;
          else if (cells[s - 1] !== FILLED) pre = fCount[prev + s - 1]!;
          // The separator cell s-1 (empty in every placement using this
          // block) is outside the [0, s-1) prefix, so charge its (1-w)
          // here; without it placements are weighted as if separators
          // were free, which distorts the marginals under real weights.
          if (pre !== 0) v += pre * Math.exp(logW[i]! - logW[s]!) * (s === 0 ? 1 : 1 - wEff(s - 1));
        }
        fCount[row + i] = v;
      }
    }
    const total = fCount[m * W + n]!;
    if (total === 0 || total < 1e-300) {
      frac.fill(0, 0, n);
      return { total: 0, frac };
    }
    // Backward weights: blocks k..m-1 in cells [i..n).
    bCount[m * W2 + n] = 1;
    for (let i = n - 1; i >= 0; i--) {
      bCount[m * W2 + i] = cells[i] === FILLED ? 0 : bCount[m * W2 + i + 1]! * (1 - wEff(i));
    }
    for (let k = 0; k <= m; k++) bCount[k * W2 + n] = k === m ? 1 : 0;
    for (let k = m - 1; k >= 0; k--) {
      const len = clue[k]!;
      const row = k * W2;
      const next = (k + 1) * W2;
      for (let i = n - 1; i >= 0; i--) {
        let v = cells[i] !== FILLED ? bCount[row + i + 1]! * (1 - wEff(i)) : 0;
        const e = i + len;
        if (e <= n && emptyPref[e] - emptyPref[i] === 0) {
          let post = 0;
          if (e === n) post = bCount[next + n]!;
          else if (cells[e] !== FILLED) post = bCount[next + e + 1]!;
          // Separator cell e, outside the [e+1, n) suffix: charge (1-w).
          if (post !== 0) v += post * Math.exp(logW[e]! - logW[i]!) * (e === n ? 1 : 1 - wEff(e));
        }
        bCount[row + i] = v;
      }
    }
    fillDiff.fill(0, 0, n + 1);
    for (let k = 0; k < m; k++) {
      const len = clue[k]!;
      const frow = k * W;
      const brow = (k + 1) * W2;
      for (let s = 0; s + len <= n; s++) {
        const e = s + len;
        if (emptyPref[e] - emptyPref[s] !== 0) continue;
        if (s > 0 && cells[s - 1] === FILLED) continue;
        if (e < n && cells[e] === FILLED) continue;
        const pre = fCount[frow + (s === 0 ? 0 : s - 1)]!;
        if (pre === 0) continue;
        const post = bCount[brow + (e === n ? n : e + 1)]!;
        if (post === 0) continue;
        const sep =
          (s === 0 ? 1 : 1 - wEff(s - 1)) * (e === n ? 1 : 1 - wEff(e));
        const ways = pre * post * Math.exp(logW[e]! - logW[s]!) * sep;
        fillDiff[s]! += ways;
        fillDiff[e]! -= ways;
      }
    }
    let run = 0;
    for (let j = 0; j < n; j++) {
      run += fillDiff[j]!;
      frac[j] = Math.min(run / total, 1);
    }
    return { total, frac };
  }

  /**
   * Enumerate the placements consistent with `cells`, up to `cap`, in
   * lexicographic start order. Each placement is a full EMPTY/FILLED
   * array of length n. Used for macro branching: deciding a whole line
   * placement at once instead of one cell at a time.
   */
  enumerate(cells: Int8Array, n: number, clue: number[], cap: number): Int8Array[] {
    const out: Int8Array[] = [];
    const cur = new Int8Array(n);
    const m = clue.length;
    const dfs = (k: number, pos: number): void => {
      if (out.length >= cap) return;
      if (k === m) {
        for (let j = pos; j < n; j++) {
          if (cells[j] === FILLED) return;
          cur[j] = EMPTY;
        }
        out.push(cur.slice());
        return;
      }
      const len = clue[k]!;
      let minRem = 0;
      for (let t = k + 1; t < m; t++) minRem += clue[t]! + 1;
      for (let s = pos; s + len + minRem <= n; s++) {
        let ok = true;
        for (let j = pos; j < s; j++) {
          if (cells[j] === FILLED) {
            ok = false;
            break;
          }
        }
        if (!ok) break;
        for (let j = s; j < s + len; j++) {
          if (cells[j] === EMPTY) {
            ok = false;
            break;
          }
        }
        if (!ok) continue;
        if (k + 1 < m) {
          if (s + len >= n) continue;
          if (cells[s + len] === FILLED) continue;
        }
        for (let j = pos; j < s; j++) cur[j] = EMPTY;
        for (let j = s; j < s + len; j++) cur[j] = FILLED;
        dfs(k + 1, s + len + 1);
        if (out.length >= cap) return;
      }
    };
    dfs(0, 0);
    return out;
  }
}

// Propagation outcomes for the standalone grid prober.
const PS_SOLVED = 0;
const PS_STALLED = 1;
const PS_CONTRADICTION = 2;
const PS_BUDGET_OUT = 3;

/**
 * Standalone propagation + failed-literal probing on a grid copy. This is
 * the workhorse that settles puzzles before the CDCL search starts: trials
 * run on copies of the grid, so the main assignment is never disturbed and
 * a trial costs only the lines it changes, and a cell is only re-probed
 * when its row or column changed since its last probe. A contradiction in
 * a trial proves the opposite value, which is forced in the grid and
 * propagated at once, so one forcing cascades into many.
 */
class GridProber {
  private puzzle: Puzzle;
  private line: LineSolver;
  private colBuf: Int8Array;
  private inQueue: Uint8Array;
  private queue: number[];
  private rowVer: Int32Array;
  private colVer: Int32Array;
  private stampRow: Int32Array;
  private stampCol: Int32Array;
  private tracking = false;
  probeTrials = 0;
  private forcedByProbe = 0;
  work = 0;
  workLimit: number;

  constructor(puzzle: Puzzle, workLimit: number) {
    this.puzzle = puzzle;
    const maxN = Math.max(puzzle.width, puzzle.height);
    let maxBlocks = 0;
    for (const c of [...puzzle.rows, ...puzzle.cols]) maxBlocks = Math.max(maxBlocks, c.length);
    this.line = new LineSolver(maxN, maxBlocks);
    this.colBuf = new Int8Array(puzzle.height);
    this.inQueue = new Uint8Array(puzzle.width + puzzle.height);
    this.queue = [];
    this.rowVer = new Int32Array(puzzle.height);
    this.colVer = new Int32Array(puzzle.width);
    this.stampRow = new Int32Array(puzzle.width * puzzle.height).fill(-1);
    this.stampCol = new Int32Array(puzzle.width * puzzle.height).fill(-1);
    this.workLimit = workLimit;
  }

  private unknownCount(grid: Int8Array): number {
    let n = 0;
    for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) n++;
    return n;
  }

  private solveLine(grid: Int8Array, id: number): number {
    const { width, height } = this.puzzle;
    let changed: number;
    if (id < height) {
      const y = id;
      const cells = grid.subarray(y * width, (y + 1) * width);
      changed = this.line.solve(cells, width, this.puzzle.rows[y]!);
      this.work += width * (this.puzzle.rows[y]!.length + 1);
    } else {
      const x = id - height;
      for (let y = 0; y < height; y++) this.colBuf[y] = grid[y * width + x]!;
      changed = this.line.solve(this.colBuf, height, this.puzzle.cols[x]!);
      this.work += height * (this.puzzle.cols[x]!.length + 1);
      if (changed > 0) {
        for (let y = 0; y < height; y++) grid[y * width + x] = this.colBuf[y]!;
      }
    }
    return changed;
  }

  propagate(grid: Int8Array, seeds: number[] | null): number {
    const { width, height } = this.puzzle;
    const total = width + height;
    this.inQueue.fill(0);
    this.queue.length = 0;
    let head = 0;
    const push = (id: number): void => {
      if (this.inQueue[id] === 0) {
        this.inQueue[id] = 1;
        this.queue.push(id);
      }
    };
    if (seeds === null) {
      for (let id = 0; id < total; id++) push(id);
    } else {
      for (const id of seeds) push(id);
    }
    while (head < this.queue.length) {
      if (this.work > this.workLimit) return PS_BUDGET_OUT;
      const id = this.queue[head++]!;
      this.inQueue[id] = 0;
      const changed = this.solveLine(grid, id);
      if (changed === -1) return PS_CONTRADICTION;
      if (changed > 0) {
        if (this.tracking) {
          if (id < height) this.rowVer[id]++;
          else this.colVer[id - height]++;
        }
        if (id < height) {
          for (let t = 0; t < changed; t++) push(height + this.line.changedIdx[t]!);
        } else {
          for (let t = 0; t < changed; t++) push(this.line.changedIdx[t]!);
        }
      }
    }
    return this.unknownCount(grid) === 0 ? PS_SOLVED : PS_STALLED;
  }

  probe(grid: Int8Array): number {
    const { width, height } = this.puzzle;
    this.tracking = true;
    try {
      for (;;) {
        const rowUnk = new Int32Array(height);
        const colUnk = new Int32Array(width);
        for (let y = 0; y < height; y++) {
          for (let x = 0; x < width; x++) {
            if (grid[y * width + x] === UNKNOWN) {
              rowUnk[y]++;
              colUnk[x]++;
            }
          }
        }
        const order: number[] = [];
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] !== UNKNOWN) continue;
          const y = Math.floor(i / width);
          const x = i % width;
          if (this.stampRow[i] !== this.rowVer[y]! || this.stampCol[i] !== this.colVer[x]!) {
            order.push(i);
          }
        }
        if (order.length === 0) return PS_STALLED;
        order.sort((a, b) => {
          const ka = Math.min(rowUnk[Math.floor(a / width)]!, colUnk[a % width]!);
          const kb = Math.min(rowUnk[Math.floor(b / width)]!, colUnk[b % width]!);
          return ka - kb || a - b;
        });
        let progress = false;
        for (const cell of order) {
          if (this.work > this.workLimit) return PS_BUDGET_OUT;
          if (this.probeTrials >= 2000 && this.forcedByProbe < 10) return PS_STALLED;
          if (grid[cell] !== UNKNOWN) continue;
          const y = Math.floor(cell / width);
          const x = cell % width;
          if (this.stampRow[cell] === this.rowVer[y]! && this.stampCol[cell] === this.colVer[x]!) continue;
          const lines = [y, height + x];
          this.probeTrials++;
          const trial = grid.slice();
          trial[cell] = FILLED;
          const r1 = this.propagate(trial, lines);
          if (r1 === PS_CONTRADICTION) {
            this.forcedByProbe++;
            grid[cell] = EMPTY;
            const r = this.propagate(grid, lines);
            if (r === PS_CONTRADICTION) return PS_CONTRADICTION;
            if (r === PS_BUDGET_OUT) return PS_BUDGET_OUT;
            if (r === PS_SOLVED) return PS_SOLVED;
            progress = true;
            continue;
          }
          if (r1 === PS_SOLVED) {
            grid.set(trial);
            return PS_SOLVED;
          }
          if (r1 === PS_BUDGET_OUT) return PS_BUDGET_OUT;
          this.probeTrials++;
          const trial2 = grid.slice();
          trial2[cell] = EMPTY;
          const r2 = this.propagate(trial2, lines);
          if (r2 === PS_CONTRADICTION) {
            this.forcedByProbe++;
            grid[cell] = FILLED;
            const r = this.propagate(grid, lines);
            if (r === PS_CONTRADICTION) return PS_CONTRADICTION;
            if (r === PS_BUDGET_OUT) return PS_BUDGET_OUT;
            if (r === PS_SOLVED) return PS_SOLVED;
            progress = true;
            continue;
          }
          if (r2 === PS_SOLVED) {
            grid.set(trial2);
            return PS_SOLVED;
          }
          if (r2 === PS_BUDGET_OUT) return PS_BUDGET_OUT;
          this.stampRow[cell] = this.rowVer[y]!;
          this.stampCol[cell] = this.colVer[x]!;
        }
        if (!progress) return PS_STALLED;
      }
    } finally {
      this.tracking = false;
    }
  }

  /** Propagate, then probe, on a grid copy. Returns the probe status. */
  run(grid: Int8Array): number {
    const r = this.propagate(grid, null);
    if (r === PS_SOLVED) return PS_SOLVED;
    if (r !== PS_CONTRADICTION && r !== PS_BUDGET_OUT) return this.probe(grid);
    return r;
  }
}

type Conflict =
  | { kind: 'clause'; idx: number }
  | { kind: 'line'; line: number; snap: number };

/** Placement-count cap: counts above this are all "very many". */
const COUNT_CAP = 1_000_000_000;

/** A line with at most this many placements is branched on as a whole. */
const PLACE_CAP = 1;
/** A line with more than this many placements is skipped by theory
 * propagation: the exact solve would force nothing there. */
const GATE = 100000;

/** Luby sequence, 1-based: 1, 1, 2, 1, 1, 2, 4, ... */
function luby(i: number): number {
  let k = 1;
  while ((1 << k) - 1 < i) k++;
  if ((1 << k) - 1 === i) return 1 << (k - 1);
  return luby(i - (1 << (k - 1)) + 1);
}

/**
 * CDCL solver for one puzzle. A literal is 2*var + value, value 1 = filled,
 * 0 = empty; the negation of a literal is lit ^ 1. The trail holds assigned
 * literals in order; trailLim[d] is the trail length when decision level
 * d + 1 began (so trailLim[0] is the end of level 0). A variable's reason
 * is 0 for a decision, a clause index + 1 for a clause reason, or
 * -(snapshot index + 1) for a theory (line) reason.
 */
class SatSolver {
  private puzzle: Puzzle;
  private width: number;
  private height: number;
  private nVars: number;
  private line: LineSolver;
  private lineBuf: Int8Array;
  private solveBuf: Int8Array;

  // Assignment state.
  private val: Int8Array;
  private level: Int32Array;
  private reason: Int32Array;
  private phase: Uint8Array;
  private trail: Int32Array;
  private trailLen = 0;
  private trailLim: number[] = [];
  private qhead = 0;
  private unassigned: number;

  // Theory state.
  private rowUnk: Int32Array;
  private colUnk: Int32Array;
  private dirtyQ: Int32Array;
  private dirtyHead = 0;
  private dirtyTail = 0;
  private inQ: Uint8Array;

  // Placement-count cache, one per line: the number of placements
  // consistent with the line's current assignment (capped at COUNT_CAP).
  // A line's count goes stale when any of its cells changes. The gate uses
  // it: a line with more than GATE placements cannot force a cell, so the
  // exact solve is skipped there until the line tightens. Decisions use it
  // too: the line with the fewest placements is the most constrained.
  private placeCount: Int32Array;
  private placeStale: Uint8Array;

  // Global-marginal cache: per-line fill fractions from line.marginals
  // (exact uniform-over-placements fractions for the line alone), one
  // slice of length maxN per line. A line's slice goes stale when any of
  // its cells changes. Decisions combine a cell's row and column
  // fractions (product of odds): a cell one line is sure about but the
  // other contradicts is near a half and is not decided confidently,
  // which is what single-line decimation got wrong on the big tier.
  private margFrac: Float64Array;
  private margStale: Uint8Array;
  private margMaxN: number;
  private forceAll = false;
  // Belief-propagation state: msgR[v] / msgC[v] are the row / column
  // factor's message to cell v, P(cell filled), damped log-odds updates.
  // Warm-started once and kept across decimation rounds; a cell's belief
  // is the normalised product of its two messages. bpW is scratch for
  // one line's incoming weights.
  private msgR: Float64Array;
  private msgC: Float64Array;
  private bpW: Float64Array;
  bpRounds = 0;
  bpCells = 0;
  // The line decisions are currently filling, one cell at a time: once the
  // search starts on the most constrained line, it stays there until the
  // line is settled, so decisions concentrate instead of scattering across
  // lines (a cell at a time is how this engine emulates branching on a
  // whole line's placement). Cleared on a restart.
  private focusLine = -1;

  // Clause database (two watched literals per clause, watched literals kept
  // at positions 0 and 1).
  private clauses: Int32Array[] = [];
  private clauseDel: number[] = [];
  private clauseAct: number[] = [];
  private watch: number[][] = [];
  private learntCount = 0;

  // Theory-reason snapshots: packed 2 bits per cell (0 unknown, 1 empty,
  // 2 filled) in one flat append-only pool.
  private snapPool: Uint8Array;
  private snapPoolLen = 0;
  private snapOff: number[] = [];
  private snapN: number[] = [];
  private snapLine: number[] = [];

  // Conflict analysis scratch.
  private seen: Uint8Array;
  private scratchLits: number[] = [];

  work = 0;
  workLimit: number;
  budgetOut = false;
  conflicts = 0;
  decisions = 0;
  restarts = 0;
  probes = 0;
  placeDecisions = 0;

  constructor(puzzle: Puzzle, workLimit: number) {
    this.puzzle = puzzle;
    this.width = puzzle.width;
    this.height = puzzle.height;
    this.nVars = puzzle.width * puzzle.height;
    const maxN = Math.max(puzzle.width, puzzle.height);
    let maxBlocks = 0;
    for (const c of [...puzzle.rows, ...puzzle.cols]) maxBlocks = Math.max(maxBlocks, c.length);
    this.line = new LineSolver(maxN, maxBlocks);
    this.lineBuf = new Int8Array(maxN);
    this.solveBuf = new Int8Array(maxN);
    this.val = new Int8Array(this.nVars).fill(-1);
    this.level = new Int32Array(this.nVars);
    this.reason = new Int32Array(this.nVars);
    this.phase = new Uint8Array(this.nVars).fill(1);
    this.trail = new Int32Array(this.nVars);
    this.unassigned = this.nVars;
    this.rowUnk = new Int32Array(puzzle.height).fill(puzzle.width);
    this.colUnk = new Int32Array(puzzle.width).fill(puzzle.height);
    this.dirtyQ = new Int32Array(1024);
    this.inQ = new Uint8Array(puzzle.width + puzzle.height);
    for (let i = 0; i < 2 * this.nVars; i++) this.watch.push([]);
    this.snapPool = new Uint8Array(1 << 20);
    this.placeCount = new Int32Array(puzzle.width + puzzle.height).fill(-1);
    this.placeStale = new Uint8Array(puzzle.width + puzzle.height).fill(1);
    this.margMaxN = maxN;
    this.margFrac = new Float64Array((puzzle.width + puzzle.height) * maxN);
    this.margStale = new Uint8Array(puzzle.width + puzzle.height).fill(1);
    this.msgR = new Float64Array(this.nVars).fill(0.5);
    this.msgC = new Float64Array(this.nVars).fill(0.5);
    this.bpW = new Float64Array(maxN);
    this.seen = new Uint8Array(this.nVars);
    this.workLimit = workLimit;
    for (let id = 0; id < puzzle.width + puzzle.height; id++) this.dirtyPush(id);
  }

  decisionLevel(): number {
    return this.trailLim.length;
  }

  private litVal(lit: number): number {
    const v = this.val[lit >> 1]!;
    if (v === -1) return -1;
    return v === (lit & 1) ? 1 : 0;
  }

  private dirtyPush(id: number): void {
    if (this.inQ[id] === 0) {
      this.inQ[id] = 1;
      this.dirtyQ[this.dirtyTail % 1024] = id;
      this.dirtyTail++;
    }
  }

  private dirtyPop(): number {
    const id = this.dirtyQ[this.dirtyHead % 1024]!;
    this.dirtyHead++;
    this.inQ[id] = 0;
    return id;
  }

  private assignLit(lit: number, lvl: number, rsn: number): void {
    const v = lit >> 1;
    this.val[v] = lit & 1;
    this.level[v] = lvl;
    this.reason[v] = rsn;
    this.phase[v] = lit & 1;
    this.trail[this.trailLen++] = lit;
    this.unassigned--;
    const y = Math.floor(v / this.width);
    const x = v % this.width;
    this.rowUnk[y]!--;
    this.colUnk[x]!--;
    this.placeStale[y] = 1;
    this.placeStale[this.height + x] = 1;
    this.margStale[y] = 1;
    this.margStale[this.height + x] = 1;
    this.dirtyPush(y);
    this.dirtyPush(this.height + x);
  }

  private backtrackTo(target: number): void {
    if (this.trailLim.length <= target) return;
    if (target === 0) this.focusLine = -1;
    const cutoff = this.trailLim[target]!;
    for (let i = this.trailLen - 1; i >= cutoff; i--) {
      const t = this.trail[i]!;
      const v = t >> 1;
      this.val[v] = -1;
      this.level[v] = 0;
      this.reason[v] = 0;
      this.unassigned++;
      const y = Math.floor(v / this.width);
      const x = v % this.width;
      this.rowUnk[y]!++;
      this.colUnk[x]!++;
      this.placeStale[y] = 1;
      this.placeStale[this.height + x] = 1;
      this.margStale[y] = 1;
      this.margStale[this.height + x] = 1;
      this.dirtyPush(y);
      this.dirtyPush(this.height + x);
    }
    this.trailLen = cutoff;
    this.trailLim.length = target;
    this.qhead = cutoff;
  }

  // ---- Placement counts and placement-guided decisions ----

  /**
   * Copy a line's current values into lineBuf and return [n, clue].
   * lineBuf is scratch shared with propagateTheory; callers use it at once.
   */
  private copyLine(id: number): { n: number; clue: number[] } {
    const { width: W, height: H } = this;
    if (id < H) {
      for (let x = 0; x < W; x++) this.lineBuf[x] = this.val[id * W + x]!;
      return { n: W, clue: this.puzzle.rows[id]! };
    }
    const x = id - H;
    for (let y = 0; y < H; y++) this.lineBuf[y] = this.val[y * W + x]!;
    return { n: H, clue: this.puzzle.cols[x]! };
  }

  /**
   * The line's placement count, recomputing it (counting DP, capped) when
   * the line changed since the last count. Counts are charged a quarter of
   * a full line solve: the counting DP is one pass where the solve is four.
   */
  private lineCount(id: number): number {
    if (this.placeStale[id] === 1) {
      const { n, clue } = this.copyLine(id);
      this.placeCount[id] = this.line.countPlacements(this.lineBuf, n, clue, COUNT_CAP);
      this.work += (n * (clue.length + 1)) >> 2;
      this.placeStale[id] = 0;
    }
    return this.placeCount[id]!;
  }

  /**
   * The most confident unknown cell of one line (fill fraction nearest to 0
   * or 1), trying the majority value first. Decimation, not splitting: on
   * the big tier the constraints are too weak to prune by splitting, so the
   * search fixes the cells the line is most sure about and lets the
   * assignment build up until propagation takes over. Null when the line
   * has no unknown cell.
   */
  private pickCellInLine(line: number): { cell: number; value: number } | null {
    const { width: W, height: H } = this;
    const { n, clue } = this.copyLine(line);
    const { total, frac } = this.line.marginals(this.lineBuf, n, clue);
    this.work += n * (clue.length + 1);
    let bestCell = -1;
    let bestScore = -1;
    let bestVal = FILLED;
    for (let j = 0; j < n; j++) {
      const cell = line < H ? line * W + j : j * W + (line - H);
      if (this.val[cell] !== -1) continue;
      const f = total === 0 ? 0.5 : frac[j]!;
      const score = Math.abs(f - 0.5);
      if (score > bestScore || (score === bestScore && cell < bestCell)) {
        bestScore = score;
        bestCell = cell;
        bestVal = f >= 0.5 ? FILLED : EMPTY;
      }
    }
    if (bestCell < 0) return null;
    return { cell: bestCell, value: bestVal };
  }

  /**
   * The line's fill fractions, recomputed (counting DP) when the line
   * changed since the last call. Returns the offset of the line's slice
   * in margFrac. Charged a full line solve: the marginals DP is two
   * counting passes.
   */
  private getMarg(id: number): number {
    if (this.margStale[id] === 1) {
      const { n, clue } = this.copyLine(id);
      const { total, frac } = this.line.marginals(this.lineBuf, n, clue);
      const off = id * this.margMaxN;
      if (total === 0) this.margFrac.fill(0.5, off, off + n);
      else this.margFrac.set(frac.subarray(0, n), off);
      this.work += n * (clue.length + 1);
      this.margStale[id] = 0;
    }
    return id * this.margMaxN;
  }

  /**
   * The next decision (restored single-line decimation): the line with
   * the fewest placements is the most constrained; decide its most
   * confident cell (fill fraction nearest to 0 or 1), trying the majority
   * value first. The global-marginal variant (product of row and column
   * odds) was tried and regressed the practice score 800k -> 600k, so
   * the single-line rule is back: on the big tier the combined marginal
   * over-commits to cells both lines merely lean on.
   */
  private pickDecision(): { cell: number; value: number } | null {
    if (this.unassigned === 0) return null;
    const { width: W, height: H } = this;
    // No focus line: always take the currently most constrained line, so a
    // misleading line cannot hold the search hostage.
    this.focusLine = -1;
    let bestLine = -1;
    let bestCount = Infinity;
    for (let id = 0; id < W + H; id++) {
      const unk = id < H ? this.rowUnk[id]! : this.colUnk[id - H]!;
      if (unk === 0) continue;
      const c = this.lineCount(id);
      if (c < bestCount) {
        bestCount = c;
        bestLine = id;
        if (c <= 1) break;
      }
    }
    if (bestLine < 0) return null;
    this.focusLine = bestLine;
    return this.pickCellInLine(bestLine);
  }

  /**
   * Macro branching: when some line has few placements left, decide the
   * whole line at once — assign every unknown cell of its most likely
   * placement (ranked by the line's marginals) as decisions at one new
   * level. One placement decision constrains dozens of cells, so a wrong
   * one contradicts fast and the learned clause prunes the combination,
   * where single-cell decisions on the big tier almost never contradict.
   * Returns false when no line is tight enough to branch on.
   */
  private tryPlacementDecision(): boolean {
    const { width: W, height: H } = this;
    let bestLine = -1;
    let bestCount = Infinity;
    for (let id = 0; id < W + H; id++) {
      const unk = id < H ? this.rowUnk[id]! : this.colUnk[id - H]!;
      if (unk === 0) continue;
      const c = this.lineCount(id);
      if (c < bestCount) {
        bestCount = c;
        bestLine = id;
        if (c <= 2) break;
      }
    }
    if (bestLine < 0 || bestCount < 2 || bestCount > PLACE_CAP) return false;
    const { n, clue } = this.copyLine(bestLine);
    const placements = this.line.enumerate(this.lineBuf, n, clue, bestCount);
    if (placements.length < 2) return false;
    this.work += placements.length * n;
    const margOff = this.getMarg(bestLine);
    let bestP = -1;
    let bestScore = -Infinity;
    for (let p = 0; p < placements.length; p++) {
      const pl = placements[p]!;
      let s = 0;
      for (let j = 0; j < n; j++) {
        let f = this.margFrac[margOff + j]!;
        if (f < 1e-6) f = 1e-6;
        else if (f > 1 - 1e-6) f = 1 - 1e-6;
        s += pl[j] === FILLED ? Math.log(f) : Math.log(1 - f);
      }
      if (s > bestScore) {
        bestScore = s;
        bestP = p;
      }
    }
    const chosen = placements[bestP]!;
    const isRow = bestLine < H;
    this.trailLim.push(this.trailLen);
    const lvl = this.trailLim.length;
    let assigned = 0;
    for (let j = 0; j < n; j++) {
      const cell = isRow ? bestLine * W + j : j * W + (bestLine - H);
      if (this.val[cell] === -1) {
        this.assignLit(2 * cell + chosen[j]!, lvl, 0);
        assigned++;
      }
    }
    if (assigned === 0) {
      this.trailLim.pop();
      return false;
    }
    this.decisions++;
    this.placeDecisions++;
    debug('place-decision line=' + bestLine + ' count=' + bestCount + ' assigned=' + assigned);
    return true;
  }

  // ---- Theory snapshots ----

  private ensureSnapPool(need: number): void {
    if (need <= this.snapPool.length) return;
    let size = this.snapPool.length;
    while (size < need) size *= 2;
    const next = new Uint8Array(size);
    next.set(this.snapPool.subarray(0, this.snapPoolLen));
    this.snapPool = next;
  }

  /** Pack a line's pre-solve values (0 unknown, 1 empty, 2 filled). */
  private addSnapshot(buf: Int8Array, n: number, line: number): number {
    const nBytes = (n + 3) >> 2;
    const off = this.snapPoolLen;
    this.ensureSnapPool(off + nBytes);
    for (let j = 0; j < n; j++) {
      const code = buf[j]! + 1;
      this.snapPool[off + (j >> 2)]! |= code << ((j & 3) * 2);
    }
    const idx = this.snapOff.length;
    this.snapOff.push(off);
    this.snapN.push(n);
    this.snapLine.push(line);
    this.snapPoolLen = off + nBytes;
    return idx;
  }

  /**
   * The reason clause of a theory snapshot, as literals: the negation of
   * every assigned cell in the snapshot. Written into scratchLits.
   */
  private snapshotNegLits(snap: number): number[] {
    const out = this.scratchLits;
    out.length = 0;
    const off = this.snapOff[snap]!;
    const n = this.snapN[snap]!;
    const line = this.snapLine[snap]!;
    const { width: W, height: H } = this;
    for (let j = 0; j < n; j++) {
      const code = (this.snapPool[off + (j >> 2)]! >> ((j & 3) * 2)) & 3;
      if (code === 0) continue;
      const value = code - 1;
      const cell = line < H ? line * W + j : j * W + (line - H);
      out.push((2 * cell + value) ^ 1);
    }
    return out;
  }

  // ---- Clause propagation (two watched literals) ----

  /**
   * Unit-propagate the learned clauses. Returns the conflicting clause
   * index, or -1. Sets budgetOut when the work limit is hit.
   */
  private propagateClauses(): number {
    while (this.qhead < this.trailLen) {
      if (this.work > this.workLimit) {
        this.budgetOut = true;
        return -1;
      }
      const t = this.trail[this.qhead++]!;
      const neg = t ^ 1;
      const w = this.watch[neg]!;
      let j = 0;
      let i = 0;
      for (; i < w.length; i++) {
        const c = w[i]!;
        if (this.clauseDel[c] === 1) continue;
        this.work++;
        const cl = this.clauses[c]!;
        if (cl[0] === neg) {
          const tmp = cl[0];
          cl[0] = cl[1];
          cl[1] = tmp;
        }
        // cl[1] is now the literal that just became false.
        const v0 = this.litVal(cl[0]!);
        if (v0 === 1) {
          w[j++] = c;
          continue;
        }
        let found = -1;
        for (let k = 2; k < cl.length; k++) {
          if (this.litVal(cl[k]!) !== 0) {
            found = k;
            break;
          }
        }
        if (found >= 0) {
          const nl = cl[found]!;
          cl[1] = nl;
          cl[found] = neg;
          this.watch[nl]!.push(c);
        } else {
          w[j++] = c;
          if (v0 === 0) {
            for (let k = i + 1; k < w.length; k++) w[j++] = w[k]!;
            w.length = j;
            return c;
          }
          this.assignLit(cl[0]!, this.decisionLevel(), c + 1);
        }
      }
      w.length = j;
    }
    return -1;
  }

  // ---- Theory propagation (line DP) ----

  private propagateTheory(): Conflict | null {
    const { width: W, height: H } = this;
    while (this.dirtyHead < this.dirtyTail) {
      if (this.work > this.workLimit) {
        this.budgetOut = true;
        return null;
      }
      const id = this.dirtyPop();
      const isRow = id < H;
      // No unk===0 skip: a fully assigned line cannot force a cell, but
      // it can contradict the assignment (no placement fits), and that
      // contradiction is only caught if the line is actually solved.
      // Skipping complete lines let a wrong complete grid pass
      // checkComplete as 'ok' (i008, BP round: 4 rows broke their clues).
      // The gate never skips a complete line (its count is 0 or 1).
      if (!this.forceAll && this.lineCount(id) > GATE) continue;
      const { n, clue } = this.copyLine(id);
      this.solveBuf.set(this.lineBuf.subarray(0, n));
      const r = this.line.solve(this.solveBuf, n, clue);
      this.work += n * (clue.length + 1);
      if (r === -1) {
        const snap = this.addSnapshot(this.lineBuf, n, id);
        return { kind: 'line', line: id, snap };
      }
      if (r > 0) {
        const snap = this.addSnapshot(this.lineBuf, n, id);
        const lvl = this.decisionLevel();
        for (let t = 0; t < r; t++) {
          const j = this.line.changedIdx[t]!;
          const cell = isRow ? id * W + j : j * W + (id - H);
          this.assignLit(2 * cell + this.solveBuf[j]!, lvl, -(snap + 1));
        }
      }
    }
    return null;
  }

  /** Propagate clauses and theory to a fixed point; null when quiet. */
  private propagate(): Conflict | null {
    for (;;) {
      const c = this.propagateClauses();
      if (c >= 0) return { kind: 'clause', idx: c };
      if (this.budgetOut) return null;
      const t = this.propagateTheory();
      if (t !== null) return t;
      if (this.budgetOut) return null;
      if (this.qhead >= this.trailLen && this.dirtyHead >= this.dirtyTail) return null;
    }
  }

  // ---- Conflict analysis (1-UIP) ----

  private analyze(confl: Conflict): { learnt: number[]; backLevel: number; uip: number } {
    const { seen } = this;
    const learnt: number[] = [];
    let pathC = 0;
    const cur = this.decisionLevel();
    let conflLits: number[];
    if (confl.kind === 'clause') {
      conflLits = Array.from(this.clauses[confl.idx]!);
    } else {
      conflLits = this.snapshotNegLits(confl.snap).slice();
    }

    const processLits = (lits: number[]): void => {
      for (const q of lits) {
        const v = q >> 1;
        if (seen[v] === 0 && this.level[v]! > 0) {
          seen[v] = 1;
          if (this.level[v]! >= cur) pathC++;
          else learnt.push(q);
        }
      }
    };

    processLits(conflLits);
    let p = -1;
    let idx = this.trailLen - 1;
    while (pathC > 0) {
      let t = -1;
      while (idx >= 0) {
        const cand = this.trail[idx--]!;
        if (seen[cand >> 1] === 1) {
          t = cand;
          break;
        }
      }
      p = t;
      pathC--;
      seen[p >> 1] = 0;
      if (pathC === 0) break;
      // The reason clause of p, as literals (p itself excluded).
      const rsn = this.reason[p >> 1]!;
      let lits: number[];
      if (rsn > 0) {
        const cl = this.clauses[rsn - 1]!;
        this.clauseAct[rsn - 1]! += 1;
        lits = this.scratchLits;
        lits.length = 0;
        for (const q of cl) if (q !== p) lits.push(q);
      } else if (rsn < 0) {
        lits = this.snapshotNegLits(-rsn - 1);
      } else {
        // A decision literal: it is the UIP of its own level, so this
        // branch is only reached when another literal at the same level
        // is still to resolve; a decision has no reason, so nothing to add.
        lits = this.scratchLits;
        lits.length = 0;
      }
      processLits(lits);
    }
    if (p === -1) {
      // No literal at the current level in the conflict: the learned
      // clause is already falsified at a lower level. Defensive path;
      // the caller backtracks and re-propagates without enqueueing.
      for (const q of learnt) seen[q >> 1] = 0;
      return { learnt, backLevel: 0, uip: -1 };
    }
    learnt.unshift(p ^ 1);
    for (const q of learnt) seen[q >> 1] = 0;
    let backLevel = 0;
    for (let i = 1; i < learnt.length; i++) {
      backLevel = Math.max(backLevel, this.level[learnt[i]! >> 1]!);
    }
    return { learnt, backLevel, uip: p ^ 1 };
  }

  private addClause(learnt: number[]): number {
    const idx = this.clauses.length;
    this.clauses.push(Int32Array.from(learnt));
    this.clauseDel.push(0);
    this.clauseAct.push(0);
    if (learnt.length > 1) {
      this.watch[learnt[0]!]!.push(idx);
      this.watch[learnt[1]!]!.push(idx);
      this.learntCount++;
    }
    return idx;
  }

  /** Handle a conflict the way the main loop does; true when a unit was forced. */
  private handleConflict(confl: Conflict): boolean {
    this.conflicts++;
    if (this.decisionLevel() === 0) return false;
    const { learnt, backLevel, uip } = this.analyze(confl);
    this.backtrackTo(backLevel);
    const ci = this.addClause(learnt);
    if (uip >= 0) this.assignLit(uip, backLevel, ci + 1);
    if (this.conflicts % 2000 === 0) this.reduceClauses();
    return true;
  }

  /**
   * Thin the learned clauses: drop the least active half of the clauses
   * longer than two literals, never deleting a clause that reasons a
   * literal on the trail, a unit, or a binary clause.
   */
  private reduceClauses(): void {
    if (this.learntCount < 10000) return;
    const locked = new Uint8Array(this.clauses.length);
    for (let i = 0; i < this.trailLen; i++) {
      const rsn = this.reason[this.trail[i]! >> 1]!;
      if (rsn > 0) locked[rsn - 1] = 1;
    }
    const cands: number[] = [];
    for (let c = 0; c < this.clauses.length; c++) {
      if (this.clauseDel[c] === 1) continue;
      const cl = this.clauses[c]!;
      if (cl.length <= 2) continue;
      if (locked[c] === 1) continue;
      cands.push(c);
    }
    if (cands.length < 1000) return;
    cands.sort((a, b) => {
      const aa = this.clauseAct[a]!;
      const ab = this.clauseAct[b]!;
      if (aa !== ab) return aa - ab;
      const la = this.clauses[a]!.length;
      const lb = this.clauses[b]!.length;
      if (la !== lb) return lb - la;
      return a - b;
    });
    const drop = Math.floor(cands.length / 2);
    for (let i = 0; i < drop; i++) {
      this.clauseDel[cands[i]!] = 1;
      this.learntCount--;
    }
  }

  // ---- Grid probing before the search ----

  // ---- Belief propagation + agreement decimation ----

  private static bpLogit(p: number): number {
    const c = p < 1e-6 ? 1e-6 : p > 1 - 1e-6 ? 1 - 1e-6 : p;
    return Math.log(c / (1 - c));
  }

  private static bpSigmoid(lo: number): number {
    if (lo > 13.8) return 1 - 1e-6;
    if (lo < -13.8) return 1e-6;
    return 1 / (1 + Math.exp(-lo));
  }

  /**
   * One BP sweep: every row factor recomputes its messages from the
   * column messages, then every column factor from the row messages.
   * A line's weighted marginals are its factor-to-cell messages given
   * the other factor's beliefs as incoming weights; updates are damped
   * halfway in log-odds. Returns the largest log-odds change this sweep.
   * Assigned cells keep their fixed value and are not updated.
   */
  private bpSweep(): number {
    const { width: W, height: H } = this;
    let maxDelta = 0;
    for (let y = 0; y < H; y++) {
      if (this.work > this.workLimit) return maxDelta;
      const { n, clue } = this.copyLine(y);
      for (let j = 0; j < n; j++) this.bpW[j] = this.msgC[y * W + j]!;
      const { total, frac } = this.line.weightedMarginals(this.lineBuf, n, clue, this.bpW);
      this.work += n * (clue.length + 1);
      if (total === 0) continue;
      for (let j = 0; j < n; j++) {
        const v = y * W + j;
        if (this.val[v] !== -1) continue;
        // Divide out this cell's own incoming column message: the row
        // factor's message to the cell must not contain the column
        // message to the same cell, or the two factors feed each other
        // back and every belief runs away to 0 or 1. In log-odds the
        // division is a subtraction.
        const oldLo = SatSolver.bpLogit(this.msgR[v]!);
        const newLo = SatSolver.bpLogit(frac[j]!) - SatSolver.bpLogit(this.msgC[v]!);
        const mixed = 0.5 * oldLo + 0.5 * newLo;
        const d = Math.abs(mixed - oldLo);
        if (d > maxDelta) maxDelta = d;
        this.msgR[v] = SatSolver.bpSigmoid(mixed);
      }
    }
    for (let x = 0; x < W; x++) {
      if (this.work > this.workLimit) return maxDelta;
      const id = H + x;
      const { n, clue } = this.copyLine(id);
      for (let j = 0; j < n; j++) this.bpW[j] = this.msgR[j * W + x]!;
      const { total, frac } = this.line.weightedMarginals(this.lineBuf, n, clue, this.bpW);
      this.work += n * (clue.length + 1);
      if (total === 0) continue;
      for (let j = 0; j < n; j++) {
        const v = j * W + x;
        if (this.val[v] !== -1) continue;
        const oldLo = SatSolver.bpLogit(this.msgC[v]!);
        const newLo = SatSolver.bpLogit(frac[j]!) - SatSolver.bpLogit(this.msgR[v]!);
        const mixed = 0.5 * oldLo + 0.5 * newLo;
        const d = Math.abs(mixed - oldLo);
        if (d > maxDelta) maxDelta = d;
        this.msgC[v] = SatSolver.bpSigmoid(mixed);
      }
    }
    return maxDelta;
  }

  /** Sweep until the largest log-odds change drops under tol or the sweep cap. */
  private bpRun(maxSweeps: number, tol: number): number {
    let sweeps = 0;
    for (; sweeps < maxSweeps; sweeps++) {
      const d = this.bpSweep();
      if (d < tol || this.work > this.workLimit) break;
    }
    return sweeps + 1;
  }

  /**
   * Belief-propagation decimation, before the CDCL search: run BP to a
   * fixed point, fix the cells both factors agree on most strongly
   * (belief >= 0.95 or <= 0.05) as decisions — never as level-0 facts,
   * so a wrong decimation is backtracked and learned like any other
   * decision — propagate, and repeat with fresh beliefs. Stops when no
   * cell clears the threshold, the work limit is hit, or the round cap
   * is reached. Returns false only when a level-0 contradiction is
   * proven (the puzzle would be unsolvable); true otherwise, including
   * when the puzzle is solved outright (checkComplete 'ok').
   */
  private bpDecimate(): boolean {
    const BP_ROUNDS = 20;
    const BP_K = 200;
    const BP_THRESH = 0.95;
    for (let round = 0; round < BP_ROUNDS; round++) {
      if (this.unassigned === 0 || this.work > this.workLimit) break;
      const sweeps = this.bpRun(40, 0.01);
      const cands: { v: number; b: number; cert: number }[] = [];
      for (let v = 0; v < this.nVars; v++) {
        if (this.val[v] !== -1) continue;
        const odds =
          (this.msgR[v]! / (1 - this.msgR[v]!)) * (this.msgC[v]! / (1 - this.msgC[v]!));
        const b = odds / (1 + odds);
        const cert = Math.abs(b - 0.5);
        if (b >= BP_THRESH || b <= 1 - BP_THRESH) cands.push({ v, b, cert });
      }
      cands.sort((a, b) => b.cert - a.cert || a.v - b.v);
      const take = cands.slice(0, BP_K);
      debug(
        'bp round=' + round + ' sweeps=' + sweeps + ' cands=' + cands.length +
          ' take=' + take.length + ' unassigned=' + this.unassigned + ' work=' + this.work,
      );
      if (take.length === 0) break;
      this.bpRounds++;
      this.bpCells += take.length;
      for (const t of take) {
        this.trailLim.push(this.trailLen);
        this.assignLit(2 * t.v + (t.b >= 0.5 ? FILLED : EMPTY), this.trailLim.length, 0);
        this.decisions++;
      }
      const confl = this.propagate();
      if (this.budgetOut) return false;
      if (confl !== null) {
        if (!this.handleConflict(confl)) return false;
      }
      if (this.unassigned === 0) {
        const r = this.checkComplete();
        if (r === 'ok') return true;
        if (r === 'budget') return false;
      }
    }
    return true;
  }

  /**
   * Run the standalone grid prober on a copy of the current assignment and
   * apply every cell it settles to the trail at level 0. Probing proves
   * each forced value (a trial contradiction), and level-0 literals are
   * never resolved in conflict analysis, so they need no reason clause;
   * the final checkComplete() verifies the finished grid against every
   * line. Returns true when the prober solved the puzzle outright.
   */
  private probeWithGrid(probeBudget: number): boolean {
    const grid = Int8Array.from(this.val);
    const prober = new GridProber(this.puzzle, probeBudget);
    const status = prober.run(grid);
    this.work += prober.work;
    this.probes = prober.probeTrials;
    let applied = 0;
    for (let v = 0; v < this.nVars; v++) {
      if (this.val[v] === -1 && grid[v] !== -1) {
        this.assignLit(2 * v + grid[v]!, 0, 0);
        applied++;
      }
    }
    debug('probe grid: status=' + status + ' applied=' + applied + ' work=' + prober.work);
    if (this.work > this.workLimit) this.budgetOut = true;
    return status === PS_SOLVED;
  }

  /**
   * The assignment is complete: verify every line with the placement gate
   * lifted, since a skipped line might contradict the final assignment.
   * Returns 'ok' when consistent, 'conflict' when a line contradicts (the
   * conflict is learned and the search continues), 'budget' when out of work.
   */
  private checkComplete(): 'ok' | 'conflict' | 'budget' {
    this.forceAll = true;
    for (let id = 0; id < this.width + this.height; id++) this.dirtyPush(id);
    const c = this.propagate();
    this.forceAll = false;
    if (this.budgetOut) return 'budget';
    if (c === null) return 'ok';
    return this.handleConflict(c) ? 'conflict' : 'budget';
  }

  solve(): boolean {
    const confl0 = this.propagate();
    if (confl0 !== null) return false;
    if (this.budgetOut) return false;
    if (this.unassigned === 0) return true;
    debug('after-level0 unassigned=' + this.unassigned + ' work=' + this.work);
    const probeBudget = Math.floor(this.workLimit / 4);
    if (this.probeWithGrid(probeBudget)) {
      const r = this.checkComplete();
      if (r === 'ok') return true;
      if (r === 'budget') return false;
    }
    debug('after-probe unassigned=' + this.unassigned + ' work=' + this.work);
    if (this.budgetOut) return false;
    if (this.unassigned === 0) return true;
    if (!this.bpDecimate()) return false;
    debug('after-bp unassigned=' + this.unassigned + ' work=' + this.work + ' bpRounds=' + this.bpRounds + ' bpCells=' + this.bpCells);
    if (this.budgetOut) return false;
    if (this.unassigned === 0) return true;

    let restartIdx = 1;
    let nextRestartAt = luby(1) * 5000;
    let conflictsSinceRestart = 0;
    for (;;) {
      if (this.budgetOut || this.work > this.workLimit) return false;
      const confl = this.propagate();
      if (this.budgetOut) return false;
      if (confl !== null) {
        conflictsSinceRestart++;
        if (!this.handleConflict(confl)) return false;
        continue;
      }
      if (this.unassigned === 0) {
        const r = this.checkComplete();
        if (r === 'ok') return true;
        if (r === 'budget') return false;
        continue;
      }
      if (conflictsSinceRestart >= nextRestartAt) {
        this.backtrackTo(0);
        conflictsSinceRestart = 0;
        restartIdx++;
        nextRestartAt = luby(restartIdx) * 5000;
        this.restarts++;
        continue;
      }
      if (this.tryPlacementDecision()) continue;
      const pick = this.pickDecision();
      if (pick === null) return true;
      const lit = 2 * pick.cell + pick.value;
      this.trailLim.push(this.trailLen);
      this.assignLit(lit, this.trailLim.length, 0);
      this.decisions++;
      this.work++;
    }
  }

  /** The current grid: FILLED -> '#', anything else -> '.'. */
  gridText(): string {
    const lines: string[] = [];
    for (let y = 0; y < this.height; y++) {
      let row = '';
      for (let x = 0; x < this.width; x++) {
        row += this.val[y * this.width + x] === FILLED ? '#' : '.';
      }
      lines.push(row);
    }
    return lines.join('\n') + '\n';
  }

  /** Debug-only check that the final grid satisfies every clue. */
  verify(): boolean {
    const { width: W, height: H } = this;
    const check = (cells: Int8Array, n: number, clue: number[]): boolean => {
      const got: number[] = [];
      let run = 0;
      for (let j = 0; j < n; j++) {
        if (cells[j] === FILLED) run++;
        else if (run > 0) {
          got.push(run);
          run = 0;
        }
      }
      if (run > 0) got.push(run);
      return got.length === clue.length && got.every((g, i) => g === clue[i]);
    };
    const buf = new Int8Array(Math.max(W, H));
    for (let y = 0; y < H; y++) {
      for (let x = 0; x < W; x++) buf[x] = this.val[y * W + x]!;
      if (!check(buf, W, this.puzzle.rows[y]!)) return false;
    }
    for (let x = 0; x < W; x++) {
      for (let y = 0; y < H; y++) buf[y] = this.val[y * W + x]!;
      if (!check(buf, H, this.puzzle.cols[x]!)) return false;
    }
    return true;
  }
}

// Work budget for the whole set, in work units. Any one puzzle may draw up
// to a share of the pool; unspent work rolls forward to later puzzles.
const TOTAL_WORK = 900_000_000;

function main(): void {
  const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
  const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
  const ids = readdirSync(I).sort();
  let pool = TOTAL_WORK;
  for (let k = 0; k < ids.length; k++) {
    const id = ids[k]!;
    const puzzle = parsePuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8'));
    const remaining = ids.length - k;
    const cap = Math.max(0, Math.min(pool, Math.ceil(pool / remaining)));
    const solver = new SatSolver(puzzle, cap);
    const solved = solver.solve();
    pool = Math.max(0, pool - solver.work);
    debug(
      id,
      puzzle.width + 'x' + puzzle.height,
      solved ? 'SOLVED' : 'unsolved',
      'work=' + solver.work,
      'conflicts=' + solver.conflicts,
      'decisions=' + solver.decisions,
      'restarts=' + solver.restarts,
      'probes=' + solver.probes,
      'placeDec=' + solver.placeDecisions,
      'bpRounds=' + solver.bpRounds,
      'bpCells=' + solver.bpCells,
      'poolLeft=' + pool,
      solved && !solver.verify() ? 'VERIFY-FAILED' : '',
    );
    mkdirSync(join(O, id), { recursive: true });
    writeFileSync(join(O, id, 'solution.txt'), solver.gridText());
  }
}

main();
