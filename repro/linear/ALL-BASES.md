# The minimum flip peak at every boundary side

Place these files with `rooted_flips.py` and `verify_linear.py` in the linear directory. The tests use the sibling geometry directory. Run Python 3.10 or newer with assertions enabled.

```sh
python3 all_bases.py heptagon.json
python3 verify_bases.py
python3 verify_bases.py --full
```

The two input triangle lists describe valid triangulations of the same strictly convex polygon with vertices numbered cyclically from 0 to N−1. Input order and face orientations are immaterial. The existing JSON field `base` is ignored. The algorithm returns N independent entries. Index b uses the edge from b to (b+1) modulo N as the fixed base throughout one path. Different entries can use different paths.

```python
from all_bases import all_bases

a = [(0,3,6), (0,1,3), (1,2,3), (3,4,6), (4,5,6)]
b = [(0,2,6), (0,1,2), (2,4,6), (2,3,4), (4,5,6)]
data = all_bases(a,b)
assert [max(s,t) for s,t,p in data] == [4,5,5,4,5,5,3]
assert [p for s,t,p in data] == [4,5,5,4,5,5,4]
```

The old base (6,0) is the sole minimizer of the endpoint bound. The entire transformation still needs a peak of four there. The two sides (0,1) and (3,4) match its optimum.

## Computation

In each triangle tree, a bottom-up pass computes the maximum depth below each node. A top-down pass counts the longest path outside each subtree. At the root the latter count is zero. To descend to a child add one to the maximum of the outside count at its parent and the downward depth of its sibling. At a boundary leaf this gives the exact depth if the leaf were selected as the entry. For the original base use the downward depth of the original root.

For every side take the larger of the two endpoint depths. The result can increase only at a strict global minimum of those values. If the minimum is tied, the profile is already exact. Otherwise relabel cyclically at that one side and issue a single call to the fixed-base algorithm. The method uses deterministic O(N) time and space in the word RAM model and explicit lists throughout. The output itself takes N entries.

## Checks

The reference computation builds flip edges and depth-filtered components directly from noncrossing diagonal sets. Cyclic relabeling moves each chosen side to the reference base. Starting at the larger endpoint depth, the reference increases the bound until the two components coincide. It uses no component labels or uniqueness assumption. A further check makes a separate fixed-base call for every side of each triangulation paired with its cyclic successor in lexicographic order. The large test compares ten selected sides of a 20,003-gon to the fixed-base routine.

The default run takes all unordered pairs with repetitions through nine vertices. For the decagon, triangulations have lexicographic indices i from 0 to 1429, and the second endpoint is i plus one of 0, 1, 7, 29, 101, 379 modulo 1430. The full run replaces this sample by every unordered pair with repetitions, including equal endpoints. See `bases-default.txt` and `bases-full.txt`.

- `pairs` counts the input pairs checked.
- `bases` counts pair and entry combinations.
- `exceptional_pairs` counts pairs with a strict increase on at least one side. The verifier checks that such a side is unique and is the strict minimizer of the endpoint bound.
- `tied_minima` counts pairs where at least two sides minimize the endpoint bound.
- `fixed_calls` counts the separate cross-checks on lexicographic successors, excluding the ten large test calls.
