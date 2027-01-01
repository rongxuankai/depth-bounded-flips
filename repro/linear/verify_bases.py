"""Cross-check entry profiles independently on convex polygons.

Use --full to visit every decagon pair as well. Run next to rooted_flips.py,
verify_linear.py, and all_bases.py with the sibling geometry folder present.
"""
from itertools import combinations_with_replacement
import sys
sys.dont_write_bytecode = True

from all_bases import all_bases
from rooted_flips import Triangulation, minimum_peak
from verify_linear import faces, triangulations, components, adjacency, edge_depths


def reroot(mesh, N, b):
    return Triangulation([tuple((i-b-1) % N for i in t) for t in mesh])


def evidence(N):
    # No label or rotation is used to construct the reference graph.
    ts = triangulations(N-1)
    graph = adjacency(ts, N-1)
    h0 = [max(edge_depths(t, N-1)) for t in ts]
    assignment = [None]*(N-1)
    for h in range(min(h0), N-1):
        adj = {i:[k for k in row if h0[k] <= h] for i,row in enumerate(graph)
               if h0[i] <= h}
        row = [None]*len(ts)
        for c, group in enumerate(components(adj)):
            for i in group:
                row[i] = c
        assignment[h] = row
    # Cyclic relabeling transports each chosen base to the reference base.
    ids = {t:i for i,t in enumerate(ts)}
    canonical = []
    for t in ts:
        def shift(b):
            return tuple(sorted(tuple(sorted(((i-b-1) % N,(j-b-1) % N))) for i,j in t))
        canonical.append([ids[shift(b)] for b in range(N)])
    meshes = [faces(d,N-1) for d in ts]
    return meshes, canonical, h0, assignment


def check(N, exhaustive):
    meshes, canonical, h0, assignment = evidence(N)
    m = len(meshes)
    if exhaustive:
        pairs = combinations_with_replacement(range(m),2)
    else:
        pairs = ((i,(i+offset) % m) for i in range(m)
                 for offset in (0,1,7,29,101,379))
    count = extra = many_best = 0
    for i,j in pairs:
        result = all_bases(meshes[i],meshes[j])
        assert len(result) == N
        bounds, exceptional = [], []
        for b,(s,t) in enumerate(zip(canonical[i],canonical[j])):
            h = max(h0[s],h0[t])
            bounds.append(h)
            p = h
            while assignment[p][s] != assignment[p][t]:
                p += 1
            assert result[b] == (h0[s],h0[t],p), (N,i,j,b,result[b],h0[s],h0[t],p)
            if p > h:
                exceptional.append(b)
        low = min(bounds)
        count += 1
        many_best += int(bounds.count(low)>1)
        if exceptional:
            assert len(exceptional) == 1
            assert bounds.count(low) == 1 and bounds[exceptional[0]] == low
            extra += 1
    # Compare each mesh at every base to the direct single-base solver,
    # using one partner per mesh in cyclic lexicographic order.
    for i in range(m):
        j = (i+1) % m
        for b,row in enumerate(all_bases(meshes[i],meshes[j])):
            a,c = reroot(meshes[i],N,b),reroot(meshes[j],N,b)
            assert row == (a.depth,c.depth,minimum_peak(a,c))
    return m, count, count*N, extra, many_best, m*N


def deep():
    N = 20003
    a = N-5
    t = [(k,k+1,N-1) for k in range(a)] + [(a,a+2,N-1), (a,a+1,a+2), (a+2,a+3,N-1)]
    u = [(N-1-k,N-1-j,N-1-i) for i,j,k in reversed(t)]
    result = all_bases(t,u)
    assert len(result) == N
    assert result[-1] == (20000,20000,20000)
    for b in (0,1,2,3,47,N//3,N//2,N-4,N-2,N-1):
        f,g = reroot(t,N,b),reroot(u,N,b)
        assert result[b] == (f.depth,g.depth,minimum_peak(f,g))
    print('PASS: mirrored deep fans', N, 'sides, best peak',min(q.peak for q in result))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    print('N triangulations pairs bases exceptional_pairs tied_minima fixed_calls')
    totals = [0]*6
    for N in range(3,11):
        row = check(N, N<=9 or '--full' in sys.argv)
        print(N,*row,flush=True)
        totals = [a+b for a,b in zip(totals,row)]
    print('Total',*totals,flush=True)
    deep()
