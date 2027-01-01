"""Compare exact.py with direct, unsplit graph search through cap four."""
from collections import deque
from functools import lru_cache
from pathlib import Path
import json
import sys
import diameters as D
import exact as E
import route as R
import preorder as P

if not __debug__:
    raise RuntimeError('Run without -O.')


def label(t, i=0):
    if t == '.':
        return i
    return label(t[0], i), label(t[1], i + D.size(t[0]))


@lru_cache(maxsize=20000)
def erase(t):
    return '.' if R.leaf(t) else (erase(t[0]), erase(t[1]))


def check_cap(h):
    by = {}
    for s in D.shapes(h):
        by.setdefault(D.size(s), []).append(s)
    counts = dict(cap=h, shapes=len(D.shapes(h)), pairs=0, reachable=0,
                  disconnected=0, shortest_path_rotations=0, largest_distance=0)
    for n, group in by.items():
        ids = {t: i for i, t in enumerate(group)}
        # Independent reference: all legal one-step moves in an unlabeled
        # graph, no root reduction or pruning, BFS from each source.
        graph = [{ids[u] for u in D.turns(s) if u in ids} for s in group]
        shapes = [label(t) for t in group]
        for i, src in enumerate(shapes):
            # The preorder implementation must preserve the original option order.
            bits = P.pack(src)
            assert P.unpack(bits, range(n)) == src
            assert list(P.turns(bits)) == [P.pack(v) for v in R.rotations(src)]
            d = {i: 0}
            todo = deque([i])
            while todo:
                v = todo.popleft()
                for w in graph[v]:
                    if w not in d:
                        d[w] = d[v] + 1
                        todo.append(w)
            cache = {}
            for j in range(i, len(group)):
                dst = shapes[j]
                r = E.solve(src, dst, h, path=True, cache=cache)
                counts['pairs'] += 1
                assert r.distance == d.get(j)
                assert r.residual_leaves <= min(n, 3*((1 << h) - n))
                if j not in d:
                    assert r.path is None
                    counts['disconnected'] += 1
                    continue
                assert r.path[0] == src and r.path[-1] == dst
                assert len(r.path) == d[j] + 1
                via = [ids[erase(t)] for t in r.path]
                assert all(w in graph[v] for v, w in zip(via, via[1:]))
                assert all(R.order(t) == tuple(range(n)) for t in r.path)
                counts['reachable'] += 1
                counts['shortest_path_rotations'] += d[j]
                counts['largest_distance'] = max(d[j], counts['largest_distance'])
            # Also test a fresh, early-stopping BFS without the row cache.
            assert E.distance(src, shapes[-1], h) == d.get(len(group)-1)
    print(counts, flush=True)
    return counts


def check_dense(a, b, h, expected):
    r = E.solve(a, b, h, path=True)
    assert r.distance == expected and len(r.path) == expected + 1
    assert r.blocks == ((5, 3),) * (expected//5)
    codes = R.encode(r.path)
    assert R.replay(a, b, h, codes)
    obj = dict(cap=h, leaves=R.size(a), vacancy=(1 << h)-R.size(a),
               fixed_splits=r.frozen_splits, blocks=[list(p) for p in r.blocks],
               residual_leaves=r.residual_leaves, distance=r.distance, codes=codes)
    print(obj, flush=True)
    return obj


def check_deep():
    # The two combs are allocated independently to exercise structural equality.
    n = 1200
    text = '(' * (n - 1) + '.' + '.)' * (n - 1)
    s, _ = R.parse(text)
    same, _ = R.parse(text)
    t = (same[0][0], (same[0][1], same[1]))
    r = E.solve(s, t, n - 1, path=True)
    assert r.distance == 1 and r.blocks == ((n, n - 1),)
    assert R.encode(r.path) == [0] and R.replay(s, t, n - 1, [0])
    assert E.distance(t, s, n - 1) == 1
    # A second root turn requires decoding an intermediate comb.
    u = (t[0][0], (t[0][1], t[1]))
    assert R.encode(E.shortest_path(s, u, n - 1)) == [0, 0]
    # Exercise every option down to the bottom of the original comb.
    deep = (0, (1, 2))
    for i in range(3, n):
        deep = (deep, i)
    assert E.distance(s, deep, n - 1) == 1
    assert R.encode([s, deep]) == [n - 3]
    assert E.distance(s, same, n - 1) == 0
    assert E.distance(s, t, n - 2) is None
    assert E.distance(s, (s[0], n), n - 1) is None
    print('PASS: deep comb, equality, illegal cap and unequal leaf words.')


def main():
    check_deep()
    rows = [check_cap(h) for h in range(5)]
    single = check_dense(*E.near_full(10), 10, 5)
    x, y = E.near_full(9)
    u, v = E.near_full(9, R.size(x))
    double = check_dense((x, u), (y, v), 10, 10)
    # Strictness at the split threshold, unequal labels and forbidden endpoints.
    a, b = ((0, 1), 2), (0, (1, 2))
    assert E.distance(a, b, 2) == E.distance(a, b, 10**9) == 1
    assert E.shortest_path(a, b) == [a, b]
    assert E.distance(a, b, 1) is None and E.distance(a, (1, (0, 2)), 2) is None
    obj = {'unordered_including_self': rows, 'near_full': [single, double]}
    p = Path(__file__).with_name('exact_results.json')
    if '--record' in sys.argv:
        p.write_text(json.dumps(obj, indent=2) + '\n')
    else:
        assert json.loads(p.read_text()) == obj
    print('PASS. All exact distances and shortest paths checked.')


if __name__ == '__main__':
    main()
