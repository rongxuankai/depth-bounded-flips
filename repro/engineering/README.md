# Exit limits and visible flips

This directory implements the construction used for the traversal tests in Section 7.4. The synthetic design and the original controls are in [traversal](../traversal/README.md). The [cavity](../survey/README.md) and [large patch](../terrain/README.md) experiments use the same planner. The [C++ replay](../runtime/README.md) measures applying an existing plan.

## Reproduction

From this directory, use CPython 3.12.16 with assertions enabled. Run the following on a working copy. The last command writes an offline illustration of one synthetic update to a directory named replay.

~~~sh
python3 -B study.py
python3 -B test_limits.py
python3 -B test_fan.py
python3 -B test_tight.py
python3 -B test_online.py
mkdir -p replay
python3 -B demo.py replay
~~~

The study compares its results with results/runs.csv, the decompressed results/states.csv.gz and results/summary.txt. The total group pools 160 main pairs and 40 additional layouts. Four stress cases are separate. Each pair has one fixed entry. For exit i, let m_i be the larger of its two endpoint depths, o_i the fixed number of exterior visits, b the maximum m_i and B the maximum m_i+o_i. Violations count paths with any excess above one.

## Choosing a path

The protected and guarded rows replay the original schedules. The policies local, joint and individual retain the prescribed dissection. Their common_ variants lock every shared diagonal, including those outside the original prescription.

- local limits the changing patch to b+1 visits.
- joint also limits each complete segment to B+1 visits.
- individual limits each exit to m_i+1 visits inside the patch. The same exterior visits occur at both endpoints and every intermediate state.

The planner computes an initial weighted witness with whole.py. A child whose weighted height decreases moves before its parent. Other children move afterwards. Inside each cell the code tries shorter fan routes. The limits include the current depths of the attached cells. Endpoints stay fixed, so a substitution leaves the surrounding schedule unchanged. The online guard checks changes to two intervals of exits and maintains the current diagonal set. The tests compare the filters and interval updates with direct enumeration or replay.

With every shared diagonal locked, 31 of 200 local paths exceed the whole-segment limit. The joint policy eliminates these excesses with 12,412 flips in place of 11,935. Individual limits require 19,303 flips in this experiment. Planning and live checks have different costs. See [BENCH.md](BENCH.md) for the separate fan selection measurements.
