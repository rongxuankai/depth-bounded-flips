# Convex polygon flip graphs under a depth cap

This experiment uses the cyclic order of a strictly convex polygon. The vertices are 0 through n and its fixed base is (0,n). The polygon has N = n+1 vertices. There are no interior vertices. Each row of polygons.csv represents one polygon size and one inclusive depth cap.

## Run

Python 3.10 or newer suffices. The experiment uses the standard library and the copy of route.py included here. Run from this directory with assertions enabled. The first command checks the saved table. The second additionally checks each diameter with queue-based breadth-first search from every eligible triangulation.

```sh
python3 check_polygons.py
python3 check_polygons.py --scalar
```

To intentionally regenerate polygons.csv, add --write. The comparison uses the file's exact bytes, including LF line endings. The reference run used Python 3.12.16.

## What is enumerated

1. For N from 3 through 11, list the N(N−3)/2 diagonals. A pair of diagonals conflicts exactly when the endpoints strictly alternate in cyclic order. Enumerate all sets of N−3 nonconflicting diagonals, in increasing order. Each such set triangulates the polygon. Check uniqueness and the Catalan count C_(N−2).
2. Delete each diagonal in turn and group equal remainders. Every remainder has exactly two extensions. The two deleted diagonals cross. Connect the corresponding triangulations and check that each has exactly N−3 distinct neighbors.
3. On the non-base side (k,k+1), depth equals one plus the number of diagonals (a,b) with a ≤ k < b. These are exactly the separating diagonals between the base and that side. The first triangle accounts for the additive one.
4. Induce the graph on triangulations whose maximum side depth is at most h, for every integer h from ceil(log₂ n) through n−1. Obtain components by graph traversal. Within each component run breadth-first search from all vertices. The default implementation packs simultaneous sources into integer bit sets. At round zero each vertex knows itself. Each round unions the previous sets at the vertex and all its neighbors. After d rounds this set contains exactly the sources at distance at most d. The first round in which every set is full is the component diameter, including zero for a singleton.
5. Separately recover the ordered tree by locating the unique base triangle recursively. Compare all side depths against route.depths and each full neighbor set against route.rotations. At every cap, test that route.key is constant on each graph component and different on distinct components. These two conditions verify the reachability prediction for every eligible pair without enumerating individual label comparisons. No tree operation enters the graph construction, cap test, traversal, or distance computation.

## Table conventions

| Column | Meaning |
| --- | --- |
| N, n, h | Number of vertices, number of non-base sides, depth cap |
| states, edges | Vertices and undirected edges of the induced flip graph |
| components, max_component | Number of components and largest component size |
| D | Maximum among all component diameters |
| prefix_D | Largest D for the same polygon size over caps up to and including h |
| distinct_pairs | Unordered pairs of distinct eligible vertices, one count per cap |
| reachable | Sum of binomial(component size, 2) over the components |
| disconnected | distinct_pairs minus reachable |
| component_sizes_and_diameters | One size:diameter pair per component, sorted by decreasing size then decreasing diameter |

The 29 graphs contain 6,917 distinct triangulations before repeated occurrences under different caps are counted. Summing rows gives 22,426 vertex occurrences, 79,707 undirected edge occurrences and 35,515,709 pair occurrences. Of these, 35,509,449 pairs are reachable and 6,260 are disconnected. Four graphs are disconnected, at (N,h) equal to (7,3), (8,3), (10,4) and (11,4).

The computation is a finite check of the implementation and examples. The general interval-model results are proved separately in Lean.
