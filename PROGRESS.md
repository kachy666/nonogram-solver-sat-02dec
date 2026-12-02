# nonogram-solver-sat-02dec — progress

## Status 2026-12-02 ~22:50 WIB (builder ac2fcc74 — BP decimation phase)

- **Practice score (grade-local, kit scorer): 1,000,000 / 1,000,000** — i001–i010 ALL SOLVED. Full-set wall ~15s (limit 60s), work 321M/900M pool. `passed=1`, `answered=10`. Determinism verified: two runs byte-identical.
- **Fresh-seed robustness (kit draw.ts): seedA 9/10, seedB 10/10, seedC 10/10.** Only miss: seedA i007 (70×62) — BP stalls, CDCL exhausts its share.
- **Repo: NOT created — creation blocked, coordinator must create it.** `gh` is not logged in on this machine, and the GitHub App integration refuses repo creation (`POST /user/repos: 403 Resource not accessible by integration`). The repo kachy666/nonogram-solver-sat-02dec does NOT exist yet (verified via search). Local git only: root 9a8117b (.makefun/freshness.json alone, drand round 34472142) + 732dc48 (LICENSE) + be62fd8 (600k baseline) + 83825dc (BP decimation 10/10) + bc6e22e (ROUNDS=20, README, soundness fix). **Coordinator: create the public repo (browser/GitHub UI), then push preserving the root commit — freshness.json ALONE must stay the root commit — and submit with the pushed HEAD SHA.** `push_files` via the GitHub MCP can reproduce the history shape in 3 sequential commits (freshness.json alone → LICENSE → main.ts+PROGRESS.md+README.md) if git push stays unavailable.
- **Final grade-local (kit scorer, --driver process): all 10 instances 1000/1000, L1 regrade reproduced byte for byte, eligible ranked yes / prize yes.**

## What the BP phase did (this session)

1. **Weighted counting DP** (`LineSolver.weightedMarginals`): each placement weighted by the product of incoming per-cell beliefs. Bug found by unit test vs unweighted marginals + brute force on a 6-cell line: block transitions never charged the separator empty cells between blocks (factor 1 in the unweighted DP, invisible there) — fixed in forward, backward, and fill-diff passes; brute-force check then exact.
2. **Message double-counting bug**: the factor-to-cell message included the cell's own incoming message, so row/column factors fed each other back and 3,967/4,023 cells went "≥95% certain" while decimation contradicted. Fixed by dividing out the cell's own incoming message (log-odds subtraction in `bpSweep`).
3. **Decimation tuning**: K=24/round was too timid (beliefs mostly right, no cascade). K=200, THRESH=0.95, ROUNDS=20: i007 solved in 3s (1,443 cells, 0 conflicts); full practice set 10/10.
4. **Soundness hole found + fixed** (pre-existing, BP exposed it): `propagateTheory` skipped fully-assigned lines (`unk === 0`), so a wrong complete grid passed `checkComplete` as 'ok' — i008 "SOLVED" but 4 rows broke their clues (VERIFY-FAILED). Complete lines are now solved too (gate never skips them: count 0 or 1); i008 then backtracked the wrong decimation (602 conflicts) and solved correctly.

## Final code state

- `main.ts` (~1,750 lines): CDCL SAT + exact line-DP propagator + GridProber + (disabled) placement branching + (unused) global-marginal cache + BP decimation (`weightedMarginals`, `bpSweep`/`bpRun`/`bpDecimate`). GATE=100000, PLACE_CAP=1, TOTAL_WORK=900,000,000, BP_ROUNDS=20, BP_K=200, BP_THRESH=0.95. Deterministic (work-unit budgets, lowest-index tie-breaks).
- Per-instance practice (final code): i001–i006 SOLVED (probe/BP light); i007 47M work, 1,451 decisions, 0 conflicts; i008 98M work, 602 conflicts; i009 66M, 2 conflicts; i010 70M, 1 conflict.

## Remains for the coordinator

- Bundle + submit (do NOT re-run `makefun init`; anchor already exists; bundle from the kit dir per AGENTS.md lessons). Quota verified 22:48 WIB 2 Dec: can_submit TRUE, day cap 6 left, hard limit 40 left. Deadline 2026-12-04T12:00:00Z (19:00 WIB 4 Dec).
- Known limit: ~1 in 30 fresh 60–70 instances resists (seedA i007). If a further round is wanted: raise BP_ROUNDS/K, or minimise theory reasons in 1-UIP analysis — but do NOT jeopardise the verified 10/10 practice + 29/30 fresh-set state without re-measuring.

## Earlier status (superseded — kept for the record)

- **Practice score (grade-local, kit scorer): 600,000 / 1,000,000** — i001–i006 solved, i007–i010 unsolved. Full-set wall ~23–30s (limit 60s). `passed=1`, `answered=10`.
- **Repo NOT created/pushed.** GitHub repo kachy666/nonogram-solver-sat-02dec does not exist. Local git only: root 9a8117b (.makefun/freshness.json alone, drand round 34472142) + 732dc48 (LICENSE). main.ts now committed locally (see below); nothing pushed. Do NOT submit: 10/10 not reached, no rank-1 case.
- **Note on handoff figure:** the handoff said best was 800,000 with "i001–i006 solved, i007–i010 unsolved" — that parenthetical is 600,000, and 800,000 did NOT reproduce in this session under any tested config. Treat 600,000 as the verified best.

## What was tried this session (all full-set grade-local runs)

1. **Decisive GATE=1e9 i007 test (single instance, full 900M work pool, ~29s): UNSOLVED.** After level-0: 4,024/4,026 unknown; probe settled 1 cell (5.9M work, 2,001 trials); 11,111 decisions, 7,926 conflicts. Full propagation does not crack i007.
2. **Global-marginal decisions** (product of row+column odds, most-confident cell): REGRESSED/neutral — full set 600k at both GATE=1e9 and GATE=100k, and decision count dropped (marginal refresh is expensive). pickDecision restored to the previous single-line decimation (min-placement line, most-confident cell). The global-marginal cache (margFrac/getMarg) stays in main.ts unused except by tryPlacementDecision.
3. **Macro line-placement branching** (PLACE_CAP=1024: branch on a whole line placement, ranked by line marginals, assigned as one decision level): fires often (1,500–1,700 placeDec per big instance) but score stays 600k; it halves decisions-per-work vs single-cell. Currently DISABLED (PLACE_CAP=1) to leave the best-verified baseline. Code kept in main.ts (LineSolver.enumerate + SatSolver.tryPlacementDecision).
4. **GATE=100k vs 1e9:** 100k is better (far more decisions per work unit: i007 55,812 decisions vs 2,626 at 1e9). GATE=100000 kept.

## Diagnosis (unchanged)

- 60–70 tier (i007–i010): level-0 propagation settles ~2 cells; single-cell trials almost never contradict (conflict rate 2–7% of decisions); the search wanders tens of thousands of decisions deep without pruning. Learned clauses are long because theory reasons are whole-line snapshots. This CDCL shape cannot crack the tier; it needs a fundamentally stronger search.
- Most promising next step (NOT attempted — bigger than this window): BP decimation / annealing as an additional phase (the approach the 1,000,000 practice entry used): loopy belief propagation over line factors (weighted counting DP in LineSolver) to get global marginals, decimate the most certain cells, exact-propagate, repeat. Alternatively: minimise theory reasons in 1-UIP analysis (shorter learned clauses → stronger pruning), or a lean placement-DFS without CDCL overhead.

## Final code state

- `main.ts` (~1,400 lines): CDCL SAT + exact line-DP propagator + GridProber + (disabled) placement branching + (unused) global-marginal cache. GATE=100000, PLACE_CAP=1, TOTAL_WORK=900,000,000. Deterministic (work-unit budgets, lowest-index tie-breaks).
- Per-instance, best verified config (GATE=100k, old pickDecision, placement off): i001–i006 SOLVED (i005: 30M work, 9,324 probes, 0 conflicts); i007 55,812 dec / 1,407 confl; i008 41,713 / 5,706; i009 43,064 / 3,184; i010 50,208 / 1,845 — all unsolved, full work pool consumed.

## Remains for the coordinator

- Build the BP-decimation/annealing phase (or another fundamentally stronger search) and re-measure on i007–i010; only then finalize.
- Finalize path (only if practice hits 10/10): fresh-seed robustness tests (kit draw.ts, several seeds), determinism check (two runs byte-identical), README with ALL THREE badges for kachy666/nonogram-solver-sat-02dec, create public GitHub repo, push (freshness.json ALONE stays root commit), final grade-local run, then bundle + submit (coordinator's job).
- Quota (verified 22:48 WIB 2 Dec): can_submit TRUE, day cap 6 left, hard limit 40 left. Deadline 2026-12-04T12:00:00Z (19:00 WIB 4 Dec).

## Coordinator note 2026-12-02 ~22:47 WIB — remote history problem + fix
- Browser created public repo kachy666/nonogram-solver-sat-02dec EMPTY (0 commits). MCP `create_repository` 403 (App cannot create user repos). MCP `push_files` on the empty repo initialized it with its own root commit `e1c31829` "Initial commit" BEFORE the freshness commit: remote history was 4 commits (e1c31829 → 4d7fefce freshness → 38a878d3 LICENSE → 0670903c main files). That breaks the skill rule (history must BEGIN at a root commit holding ONLY .makefun/freshness.json) — submit would refuse freshness_missing. Those 3 pushed SHAs are VOID.
- Fix: browser deletes + recreates the repo empty; coordinator then pushes the root commit via MCP `create_or_update_file` (.makefun/freshness.json only, Contents API — no init commit), then `push_files` for LICENSE and for main.ts+PROGRESS.md+README.md. Remote history will be 3 commits (different SHAs from local git, same tree as local HEAD 111682b). Submit uses the REMOTE head SHA.
