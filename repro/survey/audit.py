"""Separate checks on the archived geometry, objectives and shortest paths."""
import csv, gzip, math, sys
from collections import defaultdict, deque
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import numpy as np
import survey as src

BASE=Path(__file__).resolve().parent


@lru_cache(None)
def triangulations(a,b):
    if b==a+1:
        return ((),)
    return tuple(((a,k,b),)+left+right for k in range(a+1,b)
                 for left in triangulations(a,k) for right in triangulations(k,b))


def internals(ts,m):
    all_arcs={e for t in ts for e in combinations(t,2)}
    assert len(all_arcs)==2*m-3
    return frozenset((a,b) for a,b in all_arcs if 1<b-a<m-1)


@lru_cache(None)
def graph(m):
    # Independent adjacency by equality of all but one diagonal.
    faces={internals(ts,m):ts for ts in triangulations(0,m-1)}
    assert len(faces)==math.comb(2*(m-2),m-2)//(m-1)
    keys=defaultdict(list)
    adjacent=defaultdict(list)
    cost={}
    for ds in faces:
        for edge in ds:
            keys[ds-{edge}].append(ds)
        cost[ds]=tuple(1+sum(a<=i<b for a,b in ds) for i in range(m-1))
    for a,b in keys.values():
        adjacent[a].append(b)
        adjacent[b].append(a)
    return faces,adjacent,cost


def dist(adj,cost,s,t,cap):
    seen={s}
    q=deque([(s,0)])
    while q:
        u,d=q.popleft()
        if u==t:return d
        for v in adj[u]:
            if v in seen or not s&t<=v:continue
            if cap and any(a>b for a,b in zip(cost[v],cap)):continue
            seen.add(v)
            q.append((v,d+1))
    raise AssertionError('No feasible path')


def parse(x):
    return frozenset(tuple(map(int,p.split('-'))) for p in x.split())


def xy(P):
    return np.array([p[:2] for p in P],dtype=np.int64)


def check_dt(tris,P,i,all_points):
    # Test every surviving site against each new triangle by lifted coordinates.
    for a,b,c in tris:
        abc=xy([P[a],P[b],P[c]])
        def lift(a):
            return np.column_stack((a,np.sum(a*a,axis=1)))
        x,y,z=lift(abc)
        normal=np.cross(y-x,z-x)
        assert normal[2]>0
        above=(all_points-x)@normal
        assert np.all(above[:i]>=0) and np.all(above[i+1:]>=0)


def value(P,obs,ts):
    # Count each test or training point at its first containing triangle.
    xy0=xy(P)
    h=np.array([p[2] for p in P])
    samples=xy([p for p,_ in obs])
    z=np.array([p[2] for p,_ in obs])
    held=np.array([k for _,k in obs])
    seen=np.zeros(len(obs),bool)
    e=np.zeros(len(obs),float)
    for a,b,c in ts:
        u,v,w=xy0[a],xy0[b],xy0[c]
        M=np.column_stack((v-u,w-u))
        ab=(samples-u)@np.linalg.inv(M).T
        use=(~seen)&(ab.min(axis=1)>=-1.e-10)&(ab.sum(axis=1)<=1+1.e-10)
        e[use]=(h[a]+ab[use]@np.array([h[b]-h[a],h[c]-h[a]])-z[use])**2
        seen|=use
    assert seen.all()
    return e[~held].sum(),e[held].sum()


def matches(x,y):
    return math.isclose(float(x),float(y),abs_tol=1.e-7,rel_tol=1.e-10)


def main():
    if not __debug__:raise RuntimeError('Keep assertions enabled.')
    z,points=src.load()
    x=xy(points)
    lifted=np.column_stack((x,np.sum(x*x,axis=1)))
    cases=list(csv.DictReader((BASE/'cavities.csv').open()))
    paths=iter(csv.DictReader((BASE/'paths.csv').open()))
    f=gzip.open(BASE/'states.csv.gz','rt')
    states=iter(csv.DictReader(f))
    entries=[]
    eligible=0
    heldout=set()
    for i,r in enumerate(cases):
        if r['status'] not in ('same','changed'):continue
        eligible+=1
        ids=list(map(int,r['ring'].split()))
        P=[points[k] for k in ids]
        m=len(P)
        faces,adj,cost=graph(m)
        S,T=parse(r['start']),parse(r['target'])
        check_dt(faces[S],P,i,lifted)
        obs=src.samples(P,points[i],z)
        # Direct objective scan over every triangulation, using the same triangle scores.
        scores={t:src.score_triangle(P,t,obs)[0] for t in combinations(range(m),3)}
        assert sum(scores[t] for t in faces[T])==min(sum(scores[t] for t in ts) for ts in faces.values())
        for state,name in ((S,'start'),(T,'target')):
            train,test=value(P,obs,faces[state])
            assert matches(train,r['train_sse_'+name]) and matches(test,r['test_sse_'+name])
        if S==T:continue
        heldout.update(p[:2] for p,k in obs if k)
        for j in range(m):
            def relabel(ds):
                return frozenset(tuple(sorted(((a-j)%m,(b-j)%m))) for a,b in ds)
            s,t=relabel(S),relabel(T)
            cap=[max(a,b)+1 for a,b in zip(cost[s],cost[t])]
            lens=[dist(adj,cost,s,t,c) for c in [None,cap]]
            for idx,method in enumerate(('shortest','capped','planned')):
                row=next(paths)
                assert (int(row['vertex']),int(row['entry']),row['method'])==(i,j,method)
                L=int(row['flips'])
                if idx<2:assert L==lens[idx]
                else:
                    assert L>=lens[1]
                    entries.append((m,L,lens[1],lens[0],i,int(row['angle_drop']),int(row['held_out_overshoot'])))
                u=s
                for step in range(L+1):
                    ref=next(states)
                    assert (int(ref['vertex']),int(ref['entry']),ref['method'],int(ref['step']))==(i,j,method,step)
                    if step:
                        old,new=[(int(ref[k+'_a']),int(ref[k+'_b'])) for k in ('old','new')]
                        nxt=(u-{old})|{new}
                        assert nxt in adj[u] and s&t<=nxt
                        u=nxt
                    assert tuple(map(int,ref['visits'].split()))==cost[u]
                    if idx:assert all(a<=b for a,b in zip(cost[u],cap))
                assert u==t
    assert next(paths,None) is None and next(states,None) is None
    f.close()
    lines=[f'eligible={eligible} distinct_heldout_positions_in_changed_cavities={len(heldout)}']
    for lo in (3,7):
        a=[x for x in entries if x[0]>=lo]
        lines.append(f'degree>={lo} cavities={len(set(x[4] for x in a))} entries={len(a)} multistep={sum(x[1]>1 for x in a)}')
        lines.append(f'shortest={sum(x[3] for x in a)} capped={sum(x[2] for x in a)} planned={sum(x[1] for x in a)}')
        lines.append(f'planned_optimal={sum(x[1]==x[2] for x in a)} max_gap={max(x[1]-x[2] for x in a)}')
    for idx,kind in [(5,'angle_drop'),(6,'held_out_overshoot')]:
        lines.append(f'{kind} paths={sum(x[idx] for x in entries)} cavities={len(set(x[4] for x in entries if x[idx]))}')
    out='\n'.join(lines)+'\n'
    p=BASE/'audit.txt'
    if '--write' in sys.argv:p.write_text(out)
    else:assert out==p.read_text()
    print(out,end='')

if __name__=='__main__':main()
