# Reachability and minimum peak from triangle lists

Run from this directory with Python 3.10 or newer. The solver is self-contained and uses only the standard library.

```sh
python3 rooted_flips.py heptagon.json --cap 3 4
```

Both inputs have depth 3. The solver returns False at cap 3, True at cap 4, and minimum peak 4. Omitting the input runs the same example. To query a different polygon, use the JSON layout in heptagon.json. The fields first and second hold the two lists of triangles. Each triangle is a triple of vertex indices. Both lists may have arbitrary face order and orientation.

Assume two valid triangulations of the same strictly convex polygon with cyclically numbered vertices 0 through n and fixed base (0,n). Renumber the vertices before use if necessary. No interior vertices or coordinates are needed. The implementation performs only basic consistency checks. The returned peak includes both endpoints.

```python
from rooted_flips import Triangulation, reachable, minimum_peak

s = Triangulation([(0, 1, 3), (1, 2, 3)], base=(0, 3))
t = Triangulation([(0, 2, 3), (0, 1, 2)], base=(0, 3))
assert s.side_depths() == [1, 2, 2]
assert reachable(s, t, 2)
assert minimum_peak(s, t) == 2
```

## Algorithm and cost model

For each triangle with sorted indices i < k < j, record the span j−i at index k. The root triangle splits the remaining split indices into two consecutive intervals. Inductively each index 1 through n−1 occurs exactly once, in inorder. Spans decrease strictly from parent to child. Thus the triangle hierarchy is the maximum Cartesian tree of this array. A monotone stack constructs it with one push and at most one pop per triangle. This step needs no adjacency input, hashing or global sorting.

The next traversal assigns levels. Its reversal evaluates the labels bottom up. Labels store indices for child references. Compare them with same_label, since records outside the root label are irrelevant. The two recursive arguments of a D label have disjoint intervals, and a T label refers only to the middle interval. All passes use explicit lists and no recursive calls. The least possible peak is the greater endpoint depth if the pair is reachable there, and one greater otherwise.

On a word RAM with O(log n)-bit indices and counters, preparation and each query take O(n) time and O(n) working space after reading the input. Caps at least n−1 are handled immediately. Powers of two saturate at 4n+1, and subsequent products by constants still fit in O(log n) bits. The bound concerns word operations. Text decoding and arbitrary-precision input parsing are separate. This program decides reachability and the minimum feasible peak. It does not output a shortest sequence.

## Independent checks

Keep the sibling geometry directory and run the command below with assertions enabled.

```sh
python3 verify_linear.py
```

The test constructs faces as three-edge cliques in enumerated diagonal sets. It compares each side depth, admissibility and the entire component partition to geometric graph traversal for all 6,917 triangulations on 3 through 11 vertices, over 29 size-and-cap combinations. Equal partitions establish agreement on all 35,515,709 distinct-endpoint pair occurrences counted across caps. The public query functions are exercised separately on 22,986 pairs of a state and a component representative, including self-pairs and repeated pairs across caps. Expected minimum peaks come from the first graph containing both endpoints in a common component. A final test uses mirrored triangulations of a 20,003-gon at depth 20,000. See verification.txt for the reference output.
