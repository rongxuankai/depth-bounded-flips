"""Independent pointwise minima over all shortest routes to each fan."""
from functools import cache
from test_fan import shapes, depth, replay
from fan import fan_path, through_fan
from tight import intervals, exact_fan_peaks, choose_tight
from random import Random


def test(n, rng):
    verts = list(range(n+1))
    m = len(shapes(0,n))
    graph = {}
    depths = {}
    boundary = {(j,j+1) for j in range(n)} | {(0,n)}
    for s in shapes(0,n):
        adj = [set() for _ in verts]
        for a,b in s|boundary:
            adj[a].add(b)
            adj[b].add(a)
        graph[s] = [[] for _ in verts]
        depths[s] = depth(s,n)
        for a,b in s:
            c,d = sorted(adj[a] & adj[b])
            t = (s-{(a,b)}) | {(c,d)}
            graph[s][c].append(t)
            graph[s][d].append(t)
    @cache
    def opt(s,k):
        # Pointwise minima. A priori these need not be achieved together.
        if not graph[s][k]:
            assert all(k in e for e in s)
            return depths[s]
        lower = [min(col) for col in zip(*(opt(t,k) for t in graph[s][k]))]
        return list(map(max,depths[s],lower))
    high = missed = 0
    for s in shapes(0,n):
        ds = depths[s]
        spans,check = intervals(verts,s)
        assert check==ds
        for k in verts:
            a,b = spans[k]
            f,actual = replay(n,s,fan_path(verts,s,k))
            f = frozenset(f)
            formula = [max(x+int(i<a or i>=b),y)
                       for i,(x,y) in enumerate(zip(ds,depths[f]))]
            assert formula==actual==opt(s,k)
            high += int(max(actual)>max(max(ds),max(depths[f])))
        t = rng.choice(shapes(0,n))
        w = [rng.randint(0,2*n) for _ in range(n)]
        def cost(arr):
            return max(x+y for x,y in zip(w,arr))
        caps = exact_fan_peaks(verts,s,t,w)
        assert caps == [max(cost(opt(s,k)),cost(opt(t,k))) for k in verts]
        b = max(cost(ds),cost(depths[t]))
        for h in (b,b+1):
            choice = choose_tight(verts,s,t,w,h)
            assert (choice is not None)==(min(caps)<=h)
            if choice is not None:
                k,length,known = choice
                route = through_fan(verts,s,t,k)
                end,peak = replay(n,s,route)
                assert len(route)==length and end==t and cost(peak)==known<=h
            else:
                missed+=1
    return m*(n+1), high, 2*m, missed


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled.')
    rng = Random(7343)
    results = [test(n,rng) for n in range(2,11)]
    for n,row in enumerate(results,2):
        print('vertices',n+1,*row)
    print('directed routes, global extra cases, weighted cap checks, infeasible')
    print(*map(sum,zip(*results)))
