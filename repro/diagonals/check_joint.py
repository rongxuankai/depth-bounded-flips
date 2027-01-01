"""Distinguish individual and joint preservation in a nine-sided polygon."""
from itertools import combinations
from check_diagonals import triangulations, adjacency, edge_depths, induced, components, shortest

def replay(removed, keep, states, graph, u, v):
    """Deleting one diagonal determines its unique replacement."""
    i = u
    assert keep <= set(states[i])
    for label in removed:
        e = divmod(label, 10)
        assert e in states[i]
        i, = [j for j in graph[i] if e not in states[j]]
        assert keep <= set(states[i])
    assert i == v

def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    n = 8
    states = triangulations(n)
    edges = adjacency(states, n)
    source = {(0,2), (0,3), (0,4), (4,7), (4,8), (5,7)}
    target = {(0,2), (0,3), (0,5), (3,5), (5,7), (5,8)}
    u, v = (states.index(tuple(sorted(z))) for z in (source, target))
    common = sorted(source & target)
    assert common == [(0,2), (0,3), (5,7)]
    for h in (4,5):
        ok = {i for i,t in enumerate(states) if max(edge_depths(t,n)) <= h}
        if h == 4:
            graph = induced(edges, ok)
            assert len(graph) == 69
            replay([3,47,48,4,24,25], {(0,2),(5,7)}, states, graph, u, v)
            replay([57,47,4,48,46,36,38,68], {(0,2),(0,3)}, states, graph, u, v)
            print("PASS: both nonagon paths, using the removed diagonals in Section 3.1.")
        for k in range(4):
            for subset in combinations(common, k):
                graph = induced(edges, {i for i in ok if set(subset).issubset(states[i])})
                d = shortest(graph, u, v)
                groups = sorted(len(c) for c in components(graph))
                print(h, subset, 'components', groups, 'distance', d)
                if h == 5:
                    assert d == 3
                elif k <= 1:
                    assert d is not None
                elif (0,3) in subset and (5,7) in subset:
                    assert d is None
                    if k == 2:
                        assert groups == [4,8]
                        assert next(len(g) for g in components(graph) if u in g) == 4
                        assert next(len(g) for g in components(graph) if v in g) == 8
                else:
                    assert d == (8 if (0,3) in subset else 6)

if __name__ == '__main__':
    main()
