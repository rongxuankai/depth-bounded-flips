"""Connected endpoints that must lose a specified common diagonal.

Run with Python >= 3.10 and assertions enabled. The default run checks the CSV
and the two explicit examples. Use --write to regenerate the table.
"""
import csv
import io
import sys
from collections import defaultdict
from math import comb
from pathlib import Path

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
geometry = HERE.parent / 'geometry'
sys.path.insert(0, str(geometry))
from check_polygons import adjacency, components, edge_depths, triangulations, encode, route


def mask(vertices):
    return sum(1 << v for v in vertices)


def induced(adj, allowed):
    return {i: [j for j in adj[i] if j in allowed] for i in sorted(allowed)}


def partition_masks(adj):
    """For each vertex, the bit set of all vertices in its component."""
    out = {}
    for group in components(adj):
        bits = mask(group)
        for v in group:
            out[v] = bits
    return out


def statistics(n, h, ts, graph, depths):
    good = {i for i, z in enumerate(depths) if z <= h}
    adj = induced(graph, good)
    whole = partition_masks(adj)
    by_edge = defaultdict(set)
    for i in good:
        for edge in ts[i]:
            by_edge[edge].add(i)

    # Store flags only for j>i. OR across common diagonals avoids double counts.
    shared = {i: 0 for i in good}
    lost = shared.copy()
    incidences = 0
    bad_edges = 0
    local_counts = defaultdict(int)
    decagon_case = (n, h) == (9, 4)
    for e, group in by_edge.items():
        restricted = partition_masks(induced(adj, group))
        on_e = mask(group)
        forced_for_e = 0
        for i in group:
            larger = ~((1 << (i + 1)) - 1)
            pairs = on_e & whole[i] & larger
            bad = pairs & ~restricted[i]
            shared[i] |= pairs
            lost[i] |= bad
            forced_for_e += bad.bit_count()
            if decagon_case:
                while bad:
                    bit = bad & -bad
                    local_counts[i, bit.bit_length() - 1] += 1
                    bad ^= bit
        incidences += forced_for_e
        bad_edges += int(forced_for_e > 0)

    connected = sum(comb(len(group), 2) for group in components(adj))
    common = sum(bits.bit_count() for bits in shared.values())
    losing = sum(bits.bit_count() for bits in lost.values())
    assert losing <= common <= connected and losing <= incidences
    if decagon_case:
        from collections import Counter
        hist = Counter(local_counts.values())
        hist[0] = common - len(local_counts)
        assert hist == {0: 2284, 1: 452, 2: 118, 3: 12, 4: 1}
        assert common == 2867 and losing == 583 and incidences == 728
        assert all(whole[i].bit_count() == 78 for i, j in local_counts)
        print('Decagon at cap 4, histogram by number of forced diagonals:',
              dict(sorted(hist.items())))
    def ratio(b):
        return f"{losing / b:.10f}" if b else ""
    return dict(N=n + 1, n=n, h=h, states=len(good), reachable_pairs=connected,
                shared_reachable_pairs=common, forced_pairs=losing,
                fraction_of_shared=ratio(common), fraction_of_reachable=ratio(connected),
                forced_incidences=incidences, affected_diagonals=bad_edges)


def shortest(adj, u, v):
    dist = {u: 0}
    q = [u]
    for i in q:
        if i == v:
            return dist[i]
        for j in adj[i]:
            if j not in dist:
                dist[j] = dist[i] + 1
                q.append(j)
    return None


def decagon(ts, graph, depths):
    """A pair losing every common diagonal simultaneously on a mandatory edge."""
    a = {(0, 3), (0, 4), (1, 3), (4, 6), (4, 9), (6, 8), (6, 9)}
    b = {(0, 3), (0, 5), (1, 3), (3, 5), (5, 9), (6, 8), (6, 9)}
    common = a & b
    assert common == {(0, 3), (1, 3), (6, 8), (6, 9)}
    U = {(0, 2), (0, 4), (2, 4), (4, 9), (5, 7), (5, 9), (7, 9)}
    V = (U - {(4, 9)}) | {(0, 5)}
    def idx(edges):
        return ts.index(tuple(sorted(edges)))
    i, j, u, v = map(idx, (a, b, U, V))
    assert not common & (U | V)
    moves4 = [((1, 3), (0, 2)), ((0, 3), (2, 4)), ((6, 8), (7, 9)),
              ((6, 9), (4, 7)), ((4, 6), (5, 7)), ((4, 7), (5, 9)),
              ((4, 9), (0, 5)), ((0, 4), (2, 5)), ((2, 4), (3, 5)),
              ((2, 5), (0, 3)), ((0, 2), (1, 3)), ((5, 7), (6, 9)),
              ((7, 9), (6, 8))]
    moves5 = [((4, 6), (5, 9)), ((4, 9), (0, 5)), ((0, 4), (3, 5))]
    codes4 = [3, 2, 6, 5, 6, 4, 1, 2, 4, 3, 4, 5, 6]
    codes5 = [4, 1, 2]
    for h, moves, codes in ((4, moves4, codes4), (5, moves5, codes5)):
        adj = induced(graph, {k for k, d in enumerate(depths) if d <= h})
        assert shortest(adj, i, j) == len(moves)
        for edge in common:
            restricted = induced(adj, {k for k in adj if edge in ts[k]})
            assert shortest(restricted, i, j) == (None if h == 4 else 3)
        if h == 4:
            assert v in adj[u] and u in adj[v]
            assert shortest(adj, i, u) == shortest(adj, v, j) == 6
            blocked = {k: [q for q in adj[k] if {k,q} != {u,v}] for k in adj}
            assert shortest(blocked, i, j) is None
            # Check all pairs which were connected before removing this edge.
            old = next(set(g) for g in components(adj) if i in g)
            sizes = sorted(len(g) for g in components(induced(blocked, old)))
            assert sizes == [39, 39]
            print('Mandatory edge splits component of size 78 into', sizes)
        k = i
        sequence = [k]
        for change, code in zip(moves, codes, strict=True):
            delete, add = change
            next_k = idx((set(ts[k]) - {delete}) | {add})
            assert next_k in adj[k]
            assert list(route.rotations(encode(ts[k], 9)))[code] == encode(ts[next_k], 9)
            k = next_k
            sequence.append(k)
        assert k == j
        if h == 4:
            assert sequence[6:8] == [u, v]
        else:
            assert all(common <= set(ts[k]) for k in sequence)
        print(f'Decagon: cap {h}, distance {len(moves)}, numbered flips {codes}')


def scalar_check(n, h, ts, graph, depths, row):
    """Independent per-edge counts using component ids and unordered pairs."""
    good = {i for i, value in enumerate(depths) if value <= h}
    adj = induced(graph, good)
    edges = defaultdict(set)
    for i in good:
        for edge in ts[i]:
            edges[edge].add(i)
    ids = {}
    for edge, vertices in edges.items():
        gs = components(induced(adj, vertices))
        ids[edge] = {u: c for c, group in enumerate(gs) for u in group}
    shared, forced, incidence = 0, 0, 0
    distribution = defaultdict(int)
    from itertools import combinations
    ss = [frozenset(s) for s in ts]
    for group in components(adj):
        for u, v in combinations(group, 2):
            common = ss[u] & ss[v]
            if not common:
                continue
            shared += 1
            count = sum(ids[e][u] != ids[e][v] for e in common)
            distribution[count] += 1
            forced += int(count > 0)
            incidence += count
    assert shared == row['shared_reachable_pairs']
    assert forced == row['forced_pairs']
    assert incidence == row['forced_incidences']
    if (n, h) == (9, 4):
        assert dict(distribution) == {0: 2284, 1: 452, 2: 118, 3: 12, 4: 1}
        print('Scalar cross-check confirms the decagon histogram.')


def example(n, ts, graph, depths):
    """Direct diagonal exchanges, cyclic vertices 0,...,n and base (0,n)."""
    if n == 7:
        fixed = (0, 6)
        initial = {(0, 2), (0, 3), (0, 6), (3, 6), (4, 6)}
        target = {(0, 2), (0, 4), (0, 6), (2, 4), (4, 6)}
        steps4 = [((0, 6), (3, 7)), ((3, 6), (4, 7)), ((3, 7), (0, 4)),
                  ((0, 3), (2, 4)), ((4, 7), (0, 6))]
        steps5 = [((3, 6), (0, 4)), ((0, 3), (2, 4))]
    elif n == 9:
        fixed = (0, 7)
        initial = {(0, 2), (0, 3), (0, 7), (3, 5), (3, 7), (5, 7), (7, 9)}
        target = {(0, 2), (0, 4), (0, 7), (2, 4), (4, 7), (5, 7), (7, 9)}
        steps4 = [((0, 7), (3, 9)), ((3, 7), (5, 9)), ((3, 9), (0, 5)),
                  ((0, 3), (2, 5)), ((3, 5), (2, 4)), ((2, 5), (0, 4)),
                  ((0, 5), (4, 9)), ((5, 9), (4, 7)), ((4, 9), (0, 7))]
        steps5 = [((3, 5), (4, 7)), ((3, 7), (0, 4)), ((0, 3), (2, 4))]
    else:
        raise ValueError(n)
    def index(diagonals):
        return ts.index(tuple(sorted(diagonals)))
    a, b = index(initial), index(target)
    assert depths[a] == depths[b] == 4
    for h, steps in ((4, steps4), (5, steps5)):
        adj = induced(graph, {i for i, depth in enumerate(depths) if depth <= h})
        face = induced(adj, {i for i in adj if fixed in ts[i]})
        assert shortest(adj, a, b) == len(steps)
        assert shortest(face, a, b) == (None if h == 4 else len(steps))
        current, u = initial.copy(), a
        for delete, add in steps:
            current.remove(delete)
            current.add(add)
            v = index(current)
            assert v in adj[u]
            if h == 5:
                assert initial & target <= current
            u = v
        assert u == b
        print(f"N={n+1}, h={h}, distance={len(steps)}, keep {fixed}:",
              shortest(face, a, b), "face component sizes:",
              sorted(map(len, components(face))))


def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    rows = []
    for n in range(2, 11):
        ts = triangulations(n)
        graph = adjacency(ts, n)
        heights = [max(edge_depths(t, n)) for t in ts]
        if n == 9:
            decagon(ts, graph, heights)
        if n in (7, 9):
            example(n, ts, graph, heights)
        for h in range((n-1).bit_length(), n):
            rows.append(statistics(n, h, ts, graph, heights))
            if "--scalar" in sys.argv:
                scalar_check(n, h, ts, graph, heights, rows[-1])
    assert len(rows) == 29
    assert sum(x['reachable_pairs'] for x in rows) == 35509449
    assert min(x['N'] for x in rows if x['forced_pairs']) == 8
    buf = io.StringIO()
    w = csv.DictWriter(buf, fieldnames=rows[0].keys(), lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    path = HERE / 'forced.csv'
    data = buf.getvalue().encode('ascii')
    if '--write' in sys.argv:
        path.write_bytes(data)
    assert path.read_bytes() == data
    print('PASS: 29 graphs, all recorded pair counts and all three examples at both caps.')
    for key in ('reachable_pairs', 'shared_reachable_pairs', 'forced_pairs', 'forced_incidences'):
        print(key, sum(r[key] for r in rows))


if __name__ == '__main__':
    main()
