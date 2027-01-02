"""Check the constructive routes independently of the exact-distance solver."""
from itertools import combinations_with_replacement
import diameters as D
import route as R

if not __debug__:
    raise RuntimeError("Run without -O.")


def label(t, i=0):
    if t == '.':
        return i
    return label(t[0], i), label(t[1], i + D.size(t[0]))


def small_caps():
    pairs = routes = 0
    for h in range(5):
        groups = {}
        for s in D.shapes(h):
            groups.setdefault(D.size(s), {})[s] = label(s)
        for n, trees in groups.items():
            graph = {a: {trees[u] for u in D.turns(t) if u in trees}
                     for t, a in trees.items()}
            component = {}
            for a in graph:
                if a in component:
                    continue
                todo = [a]
                while todo:
                    u = todo.pop()
                    if u not in component:
                        component[u] = a
                        todo.extend(graph[u])
            for a, b in combinations_with_replacement(graph, 2):
                pairs += 1
                path = R.construct(a, b, h)
                assert (path is not None) == (component[a] == component[b])
                if path is not None:
                    routes += 1
                    assert path[0] == a and path[-1] == b
                    assert len(path)-1 <= min(294*n, 232*((1 << h)-n))
                    assert all(y in graph[x] for x, y in zip(path, path[1:]))
    print(f'Caps 0–4: {pairs} pairs, {routes} routes checked.')


def larger_cases():
    count = 0
    for q in (2, 4, 8):
        h = q.bit_length()+3
        # One fill then merge, two fills, and both middle-size branches.
        for x, y, z in [(3*q, 2*q, 3*q-1), (3*q, 2*q, 4*q),
                        (4*q, q-1, 4*q-1), (3*q, q+1, 4*q)]:
            a = R.canon(11, x, y, z)
            b = R.canon(11, z, y, x)
            for s in (a, b):
                p = R.fill(s, q)
                if x+y+z <= 8*q:
                    assert R.height(p[-1]) < h and len(p)-1 <= 27*4*q
                else:
                    assert R.split(p[-1]) == (4*q, x+y+z-8*q, 4*q)
                    assert len(p)-1 <= 37*4*q
                assert p[0] == s and max(map(R.height, p)) <= h
                assert all(v in R.rotations(u) for u, v in zip(p, p[1:]))
                count += 1
            path = R.construct(a, b, h)
            assert len(path) > 1 and path[0] == a and path[-1] == b
            assert all(v in R.rotations(u) for u, v in zip(path, path[1:]))
    print(f'Caps 5–7: {count} filling walks and {count//2} complete routes checked.')


if __name__ == '__main__':
    small_caps()
    larger_cases()
