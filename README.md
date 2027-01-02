# Depth-bounded flips in convex polygon triangulations

This repository contains the proofs, algorithms and reproducibility materials for the paper *Depth-bounded flips in convex polygon triangulations*. A boundary side stays fixed during a flip sequence. The depth cap limits the number of triangles visited from that side to any exit, including both endpoints of the sequence.

## Quick checks

Run these commands from the repository root with Python assertions enabled. The first two need only the standard library. The third requires Lean 4.19.0. To inspect the two examples interactively, download the [decagon viewer](demo/Flips-Lab.html) and the [profile replay](demo/CAGD-Flip-Replay.html) and open them locally.

~~~sh
python3 -B repro/terrain/report.py
python3 -B repro/diagonals/check_diagonals.py
python3 -B repro/lean/verify.py
~~~

The [terrain report](repro/terrain/README.md) uses the stored CSV files. The checks below explain how to regenerate the inputs and individual flip traces.

## Keeping common diagonals with one extra level

Let b be the larger endpoint depth of two triangulations of an (n + 1)-gon. Any prescribed subset of common diagonals, including the entire set, can be kept at depth at most b + 1 in at most 12(n − 2) flips. The bound is linear in polygon size. A family with one prescribed diagonal needs n − 3 flips. The sharper estimate takes the smaller of two bounds, the sum of (p − 3)² over cells with p vertices and 6(2(n − 1) − b).

The same weighted construction handles a different question. Give each exit its own depth limit and assume both endpoints meet all limits. If the largest and smallest limits differ by D, at most 6(n − 1)(D + 1) flips suffice when each limit may increase by one. This query allows all interior diagonals to change.

```sh
python3 -B repro/paths/protected_paths.py
python3 -B repro/paths/comparison.py
```

The [path generator](repro/paths/) returns every intermediate triangulation and lists the exchanged diagonals. It checks all 36,804 combinations of unordered endpoints and prescribed common subsets on 3 to 8 vertices. Additional tests exercise larger weighted cells and separate exit limits. The comparison shows why the number of flips in a particular construction can exceed the shortest length. These bounds count flips. The implementation materializes entire paths for inspection.

## Common diagonals at a fixed depth

Run from the repository root with Python 3.10 or later, with assertions enabled. These checks require only the standard library.

```sh
python3 repro/diagonals/check_joint.py
python3 repro/diagonals/check_diagonals.py
python3 repro/diagonals/check_family.py
python3 repro/diagonals/check_counts.py
```

* In the nonagon, fixing [0,2] and [5,7] admits a six-flip path. Fixing [0,2] and [0,3] admits an eight-flip path. Fixing [0,3] and [5,7] together disconnects the endpoints at depth four. The first command replays both lists of removed diagonals and checks all eight protected sets at depths four and five.
* In the decagon, a shortest route at depth four takes thirteen flips. Every route at this cap has a state missing all four common diagonals. At depth five, three flips suffice with those diagonals intact. Download [the offline viewer](demo/Flips-Lab.html) and open it locally to step through both paths. Its controls are in Chinese.
* For any k ≥ 1, two triangulations of a (k + 7)-gon share exactly k diagonals. At cap k + 3 no path keeps them all. For each proper subset, a path of at most eight flips keeps that subset. The third command replays all 78 single releases through k = 12. The final command compares all rows of Table 3 with the independent single-diagonal tests. The [enumeration instructions](repro/diagonals/) include the optional C++17 rebuild of the table.

## Reproduce the calculations

The top-level folders beneath `repro/` are siblings. Preserve their layout. The geometry and solver folders contain distinct local modules with the same filename. Run each script in its own process.

| Paper | Directory | What the checks establish |
| --- | --- | --- |
| Sections 2 and 7 | [Geometry](repro/geometry/) | Flip graphs for 3–11 vertices, computed directly from diagonals |
| Sections 3 and 7 | [Common diagonals](repro/diagonals/) | Forced removals, minimal incompatible sets and the joint tests in Table 3 |
| Sections 3.3 and 7 | [Flip paths](repro/paths/) | Path construction with a prescribed dissection or separate exit limits |
| Section 4 | [Entry sides](repro/linear/ALL-BASES.md) | Linear-time reachability and minimum peaks for all possible fixed entries |
| Sections 5 and 6 | [Distances](repro/solver/) | Exact small-instance distances, near-capacity reduction and path replay |
| Section 7.3 | [Exact search measurements](repro/benchmark/) | Five near-capacity queries, raw timings and peak traced allocations for Table 4 |
| Section 7.5 | [Proof index](repro/lean/) | Lean statements, their dependencies and the scope of the formalization |

```sh
python3 repro/geometry/check_polygons.py
python3 repro/linear/all_bases.py repro/linear/heptagon.json
python3 repro/linear/verify_linear.py
python3 repro/linear/verify_bases.py --full
python3 repro/solver/diameters.py
python3 repro/solver/test_exact.py
python3 -B repro/solver/test_saturate.py
```

The full entry run compares 11,139,030 entry choices from 1,125,205 unordered endpoint pairs, including equal endpoints. It covers polygons with 3–10 vertices. The common-diagonal counts use distinct connected pairs that share a diagonal. Exact distance search can take exponential time and space. The large fan experiment concerns the peak algorithm.

## Section 7.4 and Table 5

The [weighted construction](repro/engineering/README.md) also works with a fixed dissection. Each exit can be kept within one visit of its own endpoint maximum. This stronger statement has a weight-dependent length bound.

| Experiment | Input and comparison |
| --- | --- |
| [Straight walks](repro/traversal/README.md) | Synthetic rings, prescribed dissections and checked geometric walks |
| [Terrain cavities](repro/survey/README.md) | Exact breadth-first distances after removing one sampled site at a time |
| [Larger patches](repro/terrain/README.md) | 56 locations at two sizes, with paired comparisons under three limits |
| [C++17 replay](repro/runtime/README.md) | Update and query costs for supplied plans, including an endpoint-only alternative |

The following commands compare new calculations with the saved results. They use CPython 3.12.16, NumPy 2.3.5 and Matplotlib 3.10.8, including the Jacksboro sample raster. The initial terrain network is stored. SciPy 1.17.0 is optional to regenerate it. The final command uses a C++17 compiler. Timings vary.

~~~sh
python3 -B repro/traversal/report.py
python3 -B repro/engineering/study.py
python3 -B repro/engineering/test_online.py
python3 -B repro/survey/survey.py
python3 -B repro/survey/audit.py
python3 -B repro/terrain/windows.py
python3 -B repro/terrain/audit.py
python3 -B repro/runtime/runtime.py
~~~

Across the 112 larger patches, prescribing all common diagonals reduced the total from 4,862 to 3,322 flips at the same patch limit. All 106 pairs with a common diagonal improved and the six others tied. The 31.7% reduction compares two settings of the same planner. See Table 5 for the separate Lawson comparison. The test concerns visible intermediate triangulations. It gives no interpolation error or latency guarantee.

## Reproduce Table 4

Run this command from the repository root. The benchmark includes a second search using nested pairs and a shortest-path replay for each query. Only distance computation and reduction are timed. Check the state counts and exact distances against [the recorded run](repro/benchmark/benchmark.csv). Times and peak allocations vary by machine.

```sh
PYTHONHASHSEED=0 python3 -B repro/benchmark/benchmark.py > repeat-benchmark.csv
```

## Verify the proofs

Install Lean 4.19.0 with its standard library. With the matching compiler on PATH, run

```sh
python3 repro/lean/verify.py
```

The verifier compiles in a temporary directory, compares source hashes and the dependency audit, and replays eight traces. The expected result is 347 declarations inspected and eight traces accepted. See [the formal statement index](repro/lean/README.md) for what is covered. The geometric interpretation, implementation performance and external complexity results are outside this proof check.

## Rebuild the six figures

Plotting is optional. The reference figures use Matplotlib 3.10.8.

```sh
python3 -m pip install matplotlib==3.10.8
python3 repro/figures/draw.py regenerated
python3 repro/figures/draw_diagonal.py regenerated
python3 repro/figures/fig_base.py regenerated
python3 -B repro/traversal/draw.py regenerated
```

The terrain scripts check the hash of the Jacksboro raster supplied with Matplotlib. Figure 6 reads the geometric and terrain traces included here. The reference tables and check outputs accompany their scripts. Keep LF line endings. On systems with GNU coreutils, run `sha256sum -c SHA256SUMS.txt` from the repository root to compare the files with this snapshot.
