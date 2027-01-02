"""Exhaustive checks of depth, flip validity and fan selection."""
from functools import cache
import random
from fan import fan_costs, choose_pivot, fan_path, through_fan


@cache
def shapes(a,b):
    if a+1 == b:
        return [frozenset()]
    return [x|y|frozenset(t for t in ((a,c),(c,b)) if t[1] > t[0]+1)
            for c in range(a+1,b) for x in shapes(a,c) for y in shapes(c,b)]


def depth(s,n):
    return [1+sum(a<=i<b for a,b in s) for i in range(n)]


def replay(n,s,route):
    state = set(s)
    peak = depth(s,n)
    for (a,b),(c,d) in route:
        assert a<c<b<d or c<a<d<b
        state.remove((a,b))
        assert (c,d) not in state
        assert not any(u<c<v<d or c<u<d<v for u,v in state)
        state.add((c,d))
        peak = list(map(max,peak,depth(state,n)))
    return state,peak


def verify():
    rng = random.Random(47)
    routes = queries = 0
    for n in range(2,11):
        verts = list(range(n+1))
        fans = [{tuple(sorted((k,j))) for j in verts if 1<abs(k-j)<n} for k in verts]
        profiles = [depth(t,n) for t in fans]
        for s in shapes(0,n):
            ds = depth(s,n)
            for k in verts:
                route = fan_path(verts,s,k)
                final,peak = replay(n,s,route)
                assert final == fans[k] and len(route)==len(fans[k]-s)
                assert all(z<=max(x+1,y) for x,y,z in zip(ds,profiles[k],peak))
                routes += 1
            t = rng.choice(shapes(0,n))
            w = [rng.randint(0,2*n) for _ in range(n)]
            def cost(values):
                return max(x+y for x,y in zip(w,values))
            costs = list(map(cost,profiles))
            assert costs == fan_costs(verts,w)
            cap = 1+max(cost(ds),cost(depth(t,n)))
            opts = [(len(f-s)+len(f-t), costs[k], k)
                    for k,f in enumerate(fans) if costs[k]<=cap]
            result = choose_pivot(verts,s,t,w,cap)
            if opts:
                k,d,h = result
                assert min(opts)==(d,h,k)
                path = through_fan(verts,s,t,k)
                final,peak = replay(n,s,path)
                assert final==t and cost(peak)<=cap and len(path)==d
            else:
                assert result is None
            queries += 1
    print(routes,'directed routes,',queries,'weighted pivot queries passed')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled.')
    verify()
