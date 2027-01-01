"""Exhaustive convex-polygon flip graphs. Python 3.10+, standard library.

The enumeration, edge set, cap test and graph distances use only diagonals.
The independent tree representation is invoked solely for cross-checks.
"""
import sys
sys.dont_write_bytecode = True
import argparse
import csv
import io
from collections import defaultdict, deque
from math import comb
from pathlib import Path

import route

HERE = Path(__file__).resolve().parent


def crossing(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def triangulations(n):
    """List pairwise noncrossing subsets with n-2 diagonals, in lexicographic order."""
    ds = [(i, j) for i in range(n) for j in range(i + 2, n + 1) if (i, j) != (0, n)]
    allowed_after = []
    for pos, d in enumerate(ds):
        allowed_after.append({e for e in ds[pos+1:] if not crossing(d, e)})
    compatible = dict(zip(ds, allowed_after))

    def visit(need, choices):
        if not need:
            yield ()
        else:
            for d in choices[:len(choices)-need+1] if len(choices) >= need else ():
                possible = [e for e in choices if e in compatible[d]]
                for tail in visit(need-1, possible):
                    yield (d,) + tail

    ts = list(visit(n-2, ds))
    assert len(ts) == comb(2*(n-1), n-1) // n
    assert len(ts) == len(set(ts))
    return ts


def adjacency(ts, n):
    """Match two triangulations that have the same set after one deletion."""
    buckets = defaultdict(list)
    for idx, t in enumerate(ts):
        for j, d in enumerate(t):
            buckets[t[:j] + t[j+1:]].append((idx, d))
    graph = [[] for _ in ts]
    for items in buckets.values():
        assert len(items) == 2
        (u, x), (v, y) = items
        assert crossing(x, y)
        graph[u].append(v)
        graph[v].append(u)
    assert all(len(row) == len(set(row)) == n-2 for row in graph)
    return graph


def edge_depths(t, n):
    """Base (0,n). Side (k,k+1) lies behind each enclosing diagonal."""
    return tuple(1 + sum(a <= k < b for a, b in t) for k in range(n))


def encode(t, n):
    """Recover the triangle incident to each subpolygon's base from its edges."""
    edges = set(t) | {(i, i+1) for i in range(n)} | {(0, n)}

    def build(a, b):
        if b == a+1:
            return a
        (m,) = (k for k in range(a+1, b) if (a, k) in edges and (k, b) in edges)
        return (build(a, m), build(m, b))

    return build(0, n)


def components(adj):
    """Return lists of vertex ids for the induced graph (no tree labels)."""
    found = set()
    out = []
    for v in adj:
        if v in found:
            continue
        found.add(v)
        queue = [v]
        for x in queue:
            for w in adj[x]:
                if w not in found:
                    found.add(w)
                    queue.append(w)
        out.append(queue)
    return out


def eccentricities(adj, group):
    """Breadth-first search from every vertex of one component."""
    for source in group:
        distance = {source: 0}
        queue = deque([source])
        while queue:
            x = queue.popleft()
            last = distance[x]
            for y in adj[x]:
                if y not in distance:
                    distance[y] = last + 1
                    queue.append(y)
        assert len(distance) == len(group)
        yield last


def bit_diameter(adj, group):
    """Run BFS from all sources together, with vertex sets packed into integers."""
    local = {u: i for i, u in enumerate(group)}
    graph = [[local[v] for v in adj[u]] for u in group]
    reach = [1 << j for j in range(len(group))]
    full = (1 << len(group))-1
    # At round d, reach[v] represents the sources within d edges of v.
    for d in range(len(group)):
        if all(mask == full for mask in reach):
            return d
        updated = reach.copy()
        for i, row in enumerate(graph):
            mask = reach[i]
            for j in row:
                mask |= reach[j]
            updated[i] = mask
        reach = updated
    raise AssertionError("component did not close")


def experiment(n, scalar):
    ts = triangulations(n)
    graph = adjacency(ts, n)
    ds = [edge_depths(t, n) for t in ts]
    heights = list(map(max, ds))
    trees = [encode(t, n) for t in ts]
    assert len(set(trees)) == len(ts)
    for k, t in enumerate(trees):
        assert route.order(t) == tuple(range(n))
        assert route.depths(t) == ds[k]
        assert set(route.rotations(t)) == {trees[j] for j in graph[k]}

    prefix = 0
    for h in range((n-1).bit_length(), n):
        adj = {i: [j for j in vs if heights[j] <= h]
               for i, vs in enumerate(graph) if heights[i] <= h}
        groups = components(adj)
        # Equality of partitions checks every pair, including disconnected pairs.
        labels = set()
        for group in groups:
            (label,) = {route.key(trees[i], h) for i in group}
            assert label not in labels
            labels.add(label)
        diameters = [bit_diameter(adj, g) for g in groups]
        if scalar:
            assert diameters == [max(eccentricities(adj, g)) for g in groups]
        sizes = [len(g) for g in groups]
        assert sum(sizes) == len(adj)
        D = max(diameters)
        prefix = max(prefix, D)
        connected = sum(comb(x, 2) for x in sizes)
        total = comb(len(adj), 2)
        # Each entry specifies one component as (number of states, diameter).
        spec = " ".join(f"{x}:{y}" for x, y in sorted(zip(sizes, diameters), reverse=True))
        yield dict(N=n+1, n=n, h=h, states=len(adj),
                   edges=sum(map(len, adj.values())) // 2,
                   components=len(groups), max_component=max(sizes), D=D,
                   prefix_D=prefix, distinct_pairs=total, reachable=connected,
                   disconnected=total-connected, component_sizes_and_diameters=spec)


def main():
    if not __debug__:
        raise RuntimeError("Use normal Python with assertions enabled.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--scalar", action="store_true",
                        help="also check each diameter by conventional single-source BFS")
    parser.add_argument("--write", action="store_true",
                        help="replace the local reference CSV with the new run")
    args = parser.parse_args()
    rows = []
    for n in range(2, 11):
        rows.extend(experiment(n, args.scalar))
    data = io.StringIO()
    writer = csv.DictWriter(data, fieldnames=rows[0].keys(), lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    path = HERE / "polygons.csv"
    raw = data.getvalue().encode("ascii")
    if args.write:
        path.write_bytes(raw)
    if path.read_bytes() != raw:
        raise ValueError("The recomputed table differs from polygons.csv")
    print("PASS:", len(rows), "polygon/cap graphs")
    print("Distinct triangulations:", sum(r["states"] for r in rows if r["h"] == r["n"]-1))
    for f in ["states", "edges", "distinct_pairs", "reachable", "disconnected"]:
        print("Sum across polygon/cap graphs:", f, sum(r[f] for r in rows))
    if args.scalar:
        print("All single-source BFS diameters agree with the simultaneous BFS.")


if __name__ == "__main__":
    main()
