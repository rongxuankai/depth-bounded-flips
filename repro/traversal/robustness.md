# Different layouts of prescribed interfaces

Run `python3 -B robustness.py --workers 4` from this directory with assertions
enabled. This recomputes the inputs, routes, and geometric walks, then checks
the saved files. Adding `--write` replaces only the four robustness tables.
The program uses the same Python dependencies and replay checks as
[the main experiment](README.md).

For n = 64, use seeds 20 through 39. For each seed s, a separate generator
`Random(200000 + s)` draws a uniform Catalan triangulation. From its 62
diagonals in lexicographic order sample five uniformly without replacement.
These cuts define six cells. The 20 resulting layouts are distinct. This
sampling policy weights dissections by their number of completions.

For each layout, run both endpoint ensembles with `Random(s)` and use the
near-circular embedding at seed s. The generating triangulation is used only
to choose the cuts. Both endpoints are drawn afresh within the cells.
Every pair is retained. The two ensembles share their layouts and coordinates.

The files `robustness-inputs.jsonl`, `robustness-runs.csv`,
`robustness-summary.csv` and `robustness-states.csv.gz` follow the formats of
the corresponding main-experiment files. These additional 160 paths cover
21,085 states and 1,349,440 geometric walks. Each violation below counts one
path whose peak number of patch triangles visited exceeds b+1.

| Method | Balanced median flips | Balanced violations | Uniform median flips | Uniform violations |
| --- | ---: | ---: | ---: | ---: |
| Protected | 121 | 0/20 | 150.5 | 0/20 |
| Parent first | 121 | 1/20 | 150.5 | 5/20 |
| Minimum-flip fan | 85.5 | 20/20 | 88 | 15/20 |
| Lawson | 155.5 | 19/20 | 160 | 3/20 |

This check varies the prescribed dissection at one patch size. The results
describe these two synthetic ensembles and this sampling rule.
