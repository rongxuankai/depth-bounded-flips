# Exact distance with a depth bound

Use Python 3.10 or later with assertions enabled. Run these commands from this directory.

```sh
python3 test_exact.py
python3 exact.py --path
python3 exact.py '((ab)c)' '(a(bc))' --cap 2 --path
```

The API accepts ordered full binary trees as nested pairs of integer leaves.
Both trees must have the same leaf sequence. Call `exact.solve(s, t, h, path=True)`
for a shortest path and the search profile. Omitting `h` selects the minimum
possible peak. The distance is `None` for incompatible leaf sequences, illegal
endpoints or disconnected pairs. The example without input has 1,021 leaves
and reduces to a five-leaf search.

`preorder.py` uses one byte per node. Explicit stacks handle conversion,
height tests, parsing and path replay. The recursive split step applies only
to dense subtrees and has logarithmic depth. Python dictionaries store visited
shapes. The paper analyzes a binary trie. Search time and memory can grow
exponentially. Passing a cache requests a complete search of each component,
even when the target is adjacent. Leave the cache unset for single queries.

The regression suite checks 1,200-leaf combs, all pairs through cap four
and the two near-full examples against the existing reference data.
The separate constructive routines in `route.py` still use recursion.
For deep paths use `route.encode` and `route.replay` to inspect the moves.
Printing or comparing deeply nested Python tuples directly can exceed the
interpreter recursion limit.

For the constructive bound in Section 5 run the additional test below.

    python3 -B test_saturate.py

It compares reachability with independent component searches for all
28,507 unordered equal-size pairs at caps 0 through 4, including singleton
trees and self pairs. It checks each returned edge against graph adjacency.
At caps 5 through 7 it exercises the fill and merge branches explicitly.
Both copies of route.py share the same construction. The exact solver
and these constructive paths answer different questions. The latter need
not have minimum length.
