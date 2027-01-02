# Flip paths with one extra level

Run from this directory with Python 3.10 or later, using only the standard library.

    python3 -B protected_paths.py
    python3 -B comparison.py

The outputs are in `checks.txt` and `comparison.txt`. Keep assertions enabled. These routines materialize every state for inspection. The bounds count flips. The routines do not minimize distance.

## Two queries

For a polygon with vertices 0 through n, use [0,n] as the entry side. Leaf i denotes exit [i,i+1]. Nested pairs represent adjacent subpolygons.

```python
from protected_paths import protected, individual_caps, flips, exit_depths

s = ((0, (1, 2)), 3)
t = (((0, 1), 2), 3)
route = protected(s, t, {(0, 3)})
assert list(flips(route)) == [((1, 3), (0, 2))]

route = individual_caps(s, t, [3, 3, 3, 1])
assert exit_depths(route[-1]) == (3, 3, 2, 1)
```

- `protected` takes a subset of common internal diagonals. In each cell it chooses the smaller of the squared local budget and the weighted linear budget. Checks recover the cells directly from interval containment, verify both global bounds, and test all prescribed edges at every step.
- `individual_caps` takes a separate limit for each exit. Both endpoints must meet those limits. Intermediate states may exceed each limit by at most one. With weights equal to the maximum limit minus each limit, the weighted bound gives at most 6(n−1)(D+1) flips for limit range D.

Exit depths count separating diagonals plus the entry triangle. Each successive pair of states must exchange exactly two crossing diagonals, one removed and one added.

## Coverage

The tests enumerate 36,804 unordered pairs with a choice of common diagonal subset on 3 through 8 vertices, including equal endpoints. Seeded checks cover 36 nested instances, 12 further nested instances forcing packing in the top cell, 100 weighted instances and 60 individual-limit instances. The companion comparison checks two explicit routes on each of three weighted inputs.

The pairing recurrence uses 6 times the weighted potential, with the
quadratic base case up to four leaves. The cell path generator enforces
both the sum of the squared cell budgets and 6(2(n−1)−b), where b is the
larger endpoint height. It also checks 12(n−2) for the full polygon.
