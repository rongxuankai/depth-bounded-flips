# Forced removal of common diagonals

Use Python 3.10 or later with assertions enabled. Keep this directory beside the geometry directory containing check_polygons.py and route.py. The short command reproduces the CSV, checks the decagon histogram, and verifies the three explicit examples. The optional scalar check inspects every reachable unordered pair individually, so it takes longer.

```sh
python3 check_diagonals.py
python3 check_diagonals.py --scalar
```

To regenerate the table deliberately, append --write. Only the standard library and the neighboring source files are needed.

## Definition and enumeration

An N-gon has vertices 0 through n, where N = n + 1. The base is (0,n). At depth cap h, retain the triangulations in which the largest number of triangles traversed from the base to a boundary side is at most h. All intermediate triangulations, including the endpoints, must respect this cap. For each diagonal e, form the induced subgraph on triangulations containing e. Two different endpoints sharing e force removal of e if they are connected in the full capped graph and disconnected in this induced subgraph. In that case every admissible path must remove e and later reinsert it. The particular diagonal e is specified before the path is chosen.

The code uses independent edge-set enumeration from ../geometry/check_polygons.py. Noncrossing diagonals identify each triangulation. Deleting one diagonal and matching identical remainders generates the flips. The depth test counts separating diagonals. All component and distance calculations use these direct geometric operations. The rotation order is used only to cross-check the example move numbers after the geometric checks.

For each source, use bit sets to encode larger-index endpoints in its full component that share e. Subtract endpoints in its component within the induced subgraph for e. Union these sets over diagonals to count each unordered pair once. The optional scalar method uses per-diagonal component identifiers to check these counts by looping over all pairs.

## Reading forced.csv

- N, n, h and states give the number of polygon vertices, number of non-base sides, depth cap, and number of admissible triangulations.
- reachable_pairs counts distinct unordered endpoint pairs in the same component.
- shared_reachable_pairs counts such pairs sharing at least one diagonal. Boundary edges are excluded.
- forced_pairs counts pairs for which some particular common diagonal must be removed. Different compulsory diagonals of the same pair do not increase this count. The statistic does not test whether retaining many individually avoidable diagonals together is impossible.
- fraction_of_shared and fraction_of_reachable divide forced_pairs by the corresponding pair counts. A blank denotes a zero denominator.
- forced_incidences counts each forced diagonal of each pair separately. affected_diagonals counts diagonals forced for at least one pair.

All caps from the minimum feasible cap through n - 1 are included for N = 3 through 11. Larger caps give the same graph as n - 1. Counts summed across caps include repeat appearances and are descriptive totals for this enumeration.

## Checks and examples

The smallest N exhibiting a forced diagonal in these graphs is 8. At cap 4 there are 16 affected pairs out of 789 reachable pairs with a common diagonal. For the octagon example, diagonal (0,6) cuts the restricted graph into components of sizes 2 and 4. The full capped distance is 5. At cap 5 the endpoints are joined in 2 flips preserving all common diagonals.

At N = 10 and h = 4, the 2,867 reachable pairs sharing a diagonal split as follows.

| Number of forced diagonals | Pairs |
|---:|---:|
| 0 | 2284 |
| 1 | 452 |
| 2 | 118 |
| 3 | 12 |
| 4 | 1 |

The 583 affected pairs give 728 incidences. All belong to the component of size 78. The 16-vertex component contributes no affected pairs.

The four-diagonal example has endpoints S = (((a(bc))d)((ef)((gh)i))) and T = (((a(bc))(de))(f((gh)i))). Each letter denotes one boundary side in order. The four common diagonals are (0,3), (1,3), (6,8), (6,9). Deleting the edge between U = (((ab)(cd))(e((fg)(hi)))) and V = ((((ab)(cd))e)((fg)(hi))) splits the 78-vertex component into two 39-vertex components containing S and T separately. Neither U nor V contains any of the four common diagonals. The shortest distance is 13 at cap 4 and 3 at cap 5. The 3-flip path keeps all four diagonals.

The lists below are zero-based indices in the rotation order of route.py, with options numbered before testing depth. The geometric flip sequences are given separately as deleted and inserted diagonals in check_diagonals.py.

```text
h = 4    3 2 6 5 6 4 1 2 4 3 4 5 6
h = 5    4 1 2
```

A second decagon test checks the single-diagonal obstruction at (0,7) for endpoints at distance 9 when h = 4 and distance 3 when h = 5. The enumerator checks exact distances by breadth-first search, replays every listed flip and verifies that the height-5 paths preserve all common diagonals.

## Separate versus simultaneous preservation

Run the following from this directory with assertions enabled.

```sh
python3 check_family.py
python3 check_joint.py
python3 check_counts.py
```

- For Section 3.1, `check_family.py` checks k = 1 through 12. It uses ordered trees to verify the k common diagonals and disconnection at cap k + 3 when all are fixed. Releasing the innermost diagonal permits eight flips. Releasing any other one permits six. It replays all 78 paths and checks their lengths by breadth-first search. Every proper subset is contained in one of these single-release sets. The proofs for arbitrary k are in [Common.lean](../lean/Common.lean) and [Unbounded.lean](../lean/Unbounded.lean).
- For the Section 7.2 nonagon, `check_joint.py` tests all eight subsets at caps four and five. It replays the two lists of removed diagonals, where 03 denotes [0,3]. At cap four, each diagonal can be kept alone. Fixing [0,3] and [5,7] together separates the endpoints into components with four and eight states. [Joint.lean](../lean/Joint.lean) checks both paths and the obstruction.
- `check_counts.py` cross-checks all 29 rows of joint.csv against forced.csv. The column all_together counts pairs admitting a path retaining their full set of common diagonals. Each minJ entry counts pairs for which the smallest set that cannot be kept has J diagonals. Thus min1 equals forced_pairs. Of 28,489,848 observations across caps, 3,487 fail a single-diagonal test and another 4,060 pass every single-diagonal test but fail jointly.

To regenerate joint.csv independently, use a C++17 compiler such as GCC.

```sh
g++ -O3 -std=c++17 joint_scan.cpp -o joint_scan
./joint_scan > repeat.csv
cmp repeat.csv joint.csv
```

The program recursively splits the polygon at its base triangle. It indexes every subset of each admissible triangulation's diagonals, computes components for each induced graph and records the smallest set separating each pair connected in the full capped graph. The 11-vertex limit keeps each diagonal set within a 64-bit mask and bounds the pair table.
