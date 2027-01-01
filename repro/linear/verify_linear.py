"""Compare triangle input and all component labels to diagonal-set BFS."""
import sys
sys.dont_write_bytecode = True
from itertools import combinations
from math import comb
from pathlib import Path
from rooted_flips import Triangulation, reachable, minimum_peak, same_label


sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "geometry"))
from check_polygons import triangulations, adjacency, components, edge_depths


def faces(diagonals, n):
    # In convex position a triangle on three edges of the triangulation
    # cannot contain another vertex. Extract by cliques, in reverse order.
    edges = set(diagonals) | {(i,i+1) for i in range(n)} | {(0,n)}
    return [(k,i,j) for i,j,k in combinations(range(n+1), 3)
            if (i,j) in edges and (i,k) in edges and (j,k) in edges][::-1]


def check_size(n):
    ts = triangulations(n)
    graph = adjacency(ts, n)
    side_depths = [edge_depths(t, n) for t in ts]
    depth = list(map(max, side_depths))
    inputs = [Triangulation(faces(t, n), base=(0,n)) for t in ts]
    assert all(p.n == n and p.depth == d for p, d in zip(inputs, depth))
    assert all(tuple(p.side_depths()) == d for p, d in zip(inputs, side_depths))
    component_maps = {}
    states = pairs = 0
    for h in range((n-1).bit_length(), n):
        adj = {i: [j for j in vs if depth[j] <= h]
               for i, vs in enumerate(graph) if depth[i] <= h}
        groups = components(adj)
        ids = component_maps[h] = {u: ix for ix, g in enumerate(groups) for u in g}
        labels = [p.component_label(h) for p in inputs]
        assert all((item is not None) == (i in ids) for i, item in enumerate(labels))
        # One common label per component, different across components.
        roots = [g[0] for g in groups]
        for g in groups:
            assert all(same_label(labels[g[0]], labels[u]) for u in g)
        for a, b in combinations(roots, 2):
            assert not same_label(labels[a], labels[b])
        states += len(adj)
        pairs += comb(len(adj), 2)

    # Exercise both public queries against one representative of every
    # component. Expected peaks come only from the induced graph sequence.
    queries = cross = 0
    for h, ids in component_maps.items():
        reps = {}
        for u, number in ids.items():
            reps.setdefault(number, u)
        for u in ids:
            for number, w in reps.items():
                expected = ids[u] == number
                best = min(t for t, table in component_maps.items()
                           if u in table and w in table and table[u] == table[w])
                assert reachable(inputs[u], inputs[w], h) == expected
                assert minimum_peak(inputs[u], inputs[w]) == best
                queries += 1
                cross += int(not expected)
    assert all(not reachable(p, p, p.depth - 1) for p in inputs)
    return len(ts), len(component_maps), states, pairs, queries, cross


def deep_case():
    # A long fan above a balanced four-side block makes the depth n-2.
    # The cap is below n-1, so the label pass actually runs.
    n = 20002
    a = n-4
    fs = [(k, k+1, n) for k in range(a)] + [(a,a+2,n), (a,a+1,a+2), (a+2,a+3,n)]
    first = Triangulation(fs)
    second = Triangulation([(n-k,n-j,n-i) for i,j,k in reversed(fs)])
    assert first.depth == second.depth == n-2
    assert reachable(first, second, n-2)
    assert minimum_peak(first, second) == n-2
    assert reachable(first, second, 10**100)
    print("PASS: mirrored deep fans, vertices =", n+1, "minimum peak =", n-2)


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    totals = [0]*6
    print("N shapes caps legal_states distinct_pairs query_checks cross_component_checks")
    for n in range(2, 11):
        row = check_size(n)
        print(n+1, *row)
        totals = [x+y for x,y in zip(totals,row)]
    print("Totals", *totals)
    print("PASS: depths, admissibility, all component partitions and representative queries")
    deep_case()


if __name__ == "__main__":
    main()
