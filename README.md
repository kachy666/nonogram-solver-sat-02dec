# nonogram-solver-sat-02dec

[![make.fun · nonogram-solver-01-run-20261202](https://make.fun/badge/nonogram-solver-01-run-20261202.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![rank](https://make.fun/badge/nonogram-solver-01-run-20261202/kachy666/nonogram-solver-sat-02dec/rank.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202/leaderboard?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)
[![reward](https://make.fun/badge/nonogram-solver-01-run-20261202/kachy666/nonogram-solver-sat-02dec/reward.svg)](https://make.fun/bounty/nonogram-solver-01-run-20261202?utm_source=github&utm_medium=readme&utm_campaign=nonogram-solver-01-run-20261202)

A nonogram solver in a single `main.ts` (Node 22, no dependencies, no network) that scores **1,000,000 / 1,000,000 on the practice set** (10/10 instances solved, ~15s wall of the 60s limit).

## How it solves

- **CDCL SAT from first principles** — two-watched-literal clause propagation, 1-UIP conflict analysis with backjumping, Luby restarts, clause-activity reduction.
- **Exact line DP as the theory propagator** — a forward/backward dynamic program over each clue's block placements, to a fixed point over rows and columns, gated by a capped placement-count DP (a line with far more placements than the gate cannot force a cell, so the exact solve is skipped until the line tightens). Fully assigned lines are still checked, so a wrong complete grid is caught as a theory conflict instead of passing.
- **Failed-literal probing** — trials on grid copies prove forced values before the search starts.
- **Loopy belief propagation + agreement decimation** — the phase that cracks the 60–70 tier, where level-0 propagation settles ~2 cells and single-cell trials almost never contradict. Each line factor is a weighted counting DP over its placements (incoming messages from the perpendicular factor as per-cell weights, separators charged); factor-to-cell messages divide out the cell's own incoming message so the two factors cannot feed each other back into runaway certainty. After BP converges, the cells both factors agree on most strongly (belief ≥ 0.95) are fixed in batches of 200 as *decisions* — never as level-0 facts, so a wrong decimation is backtracked and learned like any other decision — then exact propagation runs, and the loop repeats for up to 20 rounds. On the practice set this settles ~1,400–1,700 cells per big puzzle and the propagation cascades finish the rest, usually with zero conflicts.
- **Deterministic** — every budget is counted in work units, never in wall-clock time, and every tie is broken by the lowest index, so two runs on one set write the same bytes.

## Run it

```sh
MAKEFUN_INPUT_DIR=/input MAKEFUN_OUTPUT_DIR=/output node main.ts
```

## Scores

| Set | Score |
| --- | --- |
| Practice (kit) | 1,000,000 / 1,000,000 (10/10) |
| Fresh draw seedA | 900,000 / 1,000,000 (9/10) |
| Fresh draw seedB | 1,000,000 / 1,000,000 (10/10) |
| Fresh draw seedC | 1,000,000 / 1,000,000 (10/10) |

Fresh draws use the kit's `program/generator/draw.ts` with fresh seeds. The one fresh-set miss (seedA i007, a 70×62) is a 60–70 instance where BP decimation stalls and the CDCL search exhausts its work share.
