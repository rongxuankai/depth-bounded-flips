"""Independent one-vertex cavities in a sampled terrain triangulation.

The endpoint change starts after removal. The input TIN is immutable between
cavities. The measured paths never execute point removal as a diagonal flip.
"""
import argparse, csv, gzip, hashlib, io, math, random, sys
from collections import Counter, defaultdict, deque
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path
import matplotlib
import numpy as np

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'engineering'))
from study import ex, levels, pp
from online import compile_plan

SEED=20270102
N=4096
def load():
    f=Path(matplotlib.get_data_path())/'sample_data'/'jacksboro_fault_dem.npz'
    assert hashlib.sha256(f.read_bytes()).hexdigest()=='d493f50a33e82a4420494c54d1fca1539d177bdc27ab190bc5fe6e92f62fb637'
    with np.load(f) as data: z=data['elevation'].tolist()
    assert (len(z),len(z[0]))==(344,403)
    pts=[(4*(i%403),-5*(i//403),z[i//403][i%403]) for i in random.Random(SEED).sample(range(344*403),N)]
    return z,pts


def orient(a,b,c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def incircle(a,b,c,p):
    def row(q):
        x,y=q[0]-p[0],q[1]-p[1]
        return x,y,x*x+y*y
    x,y,z=row(a)
    u,v,w=row(b)
    l,m,n=row(c)
    return x*(v*n-w*m)-y*(u*n-w*l)+z*(u*m-v*l)


def triangulate(points,rebuild):
    if rebuild:
        from scipy.spatial import Delaunay
        faces=Delaunay([p[:2] for p in points]).simplices.tolist()
        def normalize(t):
            a=t.index(min(t))
            return tuple(t[a:]+t[:a])
        faces=sorted(normalize(t) for t in faces)
    else:
        with (HERE/'triangles.csv').open() as f:
            faces=[(int(t['a']),int(t['b']),int(t['c'])) for t in csv.DictReader(f)]
    rings=defaultdict(dict)
    for i,j,k in faces:
        assert orient(points[i],points[j],points[k])>0
        for a,b,c in ((i,j,k),(j,k,i),(k,i,j)):
            assert b not in rings[a]
            rings[a][b]=c
    assert len(rings)==N
    hull=set()
    for a,r in rings.items():
        for b,c in r.items():
            if a in rings[b]:
                assert incircle(points[a],points[b],points[c],points[rings[b][a]])<=0
            else:
                assert all(orient(points[a],points[b],p)>=0 for p in points)
                hull.update([a,b])
    assert len(faces)==2*N-2-len(hull)
    return rings,hull,faces


def edges(tris,m):
    return frozenset((a,b) for t in tris for a,b in combinations(t,2) if 1<b-a<m-1)


def tree(ds,n):
    all_edges=ds|frozenset((i,i+1) for i in range(n))
    def branch(i,j):
        if i+1==j:return i
        k,=(k for k in range(i+1,j) if (i,k) in all_edges and (k,j) in all_edges)
        return branch(i,k),branch(k,j)
    t=branch(0,n)
    assert pp.diagonals(t)==ds
    return t


def dual_visits(m,ds):
    """Recover triangle adjacency and count visits from the base triangle."""
    adj=ex.links(list(range(m)),ds)
    def walk(a,b):
        k,=(k for k in adj[a]&adj[b] if a<k<b)
        tris=[(a,k,b)]
        if a+1<k:tris.extend(walk(a,k))
        if k+1<b:tris.extend(walk(k,b))
        return tris
    tris=walk(0,m-1)
    assert len(tris)==m-2
    sides=defaultdict(list)
    for t in tris:
        for e in combinations(t,2):sides[e].append(t)
    neighbors=defaultdict(list)
    for e,ts in sides.items():
        if e in ds:
            x,y=ts
            neighbors[x].append(y)
            neighbors[y].append(x)
        else:assert len(ts)==1
    root,=sides[(0,m-1)]
    dist={root:1}
    queue=[root]
    for t in queue:
        for u in neighbors[t]:
            if u not in dist:
                dist[u]=dist[t]+1
                queue.append(u)
    assert len(dist)==len(tris)
    counts=tuple(dist[sides[(i,i+1)][0]] for i in range(m-1))
    assert counts==levels(ds,m-1)
    return tris,counts


def samples(P,center,z):
    cols=[p[0]//4 for p in P]
    rows=[p[1]//(-5) for p in P]
    out=[]
    for r in range(min(rows)+1,max(rows)):
        for c in range(min(cols)+1,max(cols)):
            p=4*c,-5*r,z[r][c]
            if all(orient(P[j-1],P[j],p)>0 for j in range(len(P))):
                out.append((p,p==center or (r+2*c)%3==0))
    assert center in [p for p,test in out if test]
    return out


def score_triangle(P,ids,obs):
    a,b,c=(P[i] for i in ids)
    d=orient(a,b,c)
    assert d>0
    def angle(x,y,z):
        dot=(y[0]-x[0])*(z[0]-x[0])+(y[1]-x[1])*(z[1]-x[1])
        return math.degrees(math.atan2(d,dot))
    counts=[0,0]
    sums=[0,0]
    for p,k in obs:
        u=orient(b,c,p)
        if u<0:continue
        v=orient(c,a,p)
        w=d-u-v
        if min(v,w)<0:continue
        factor=1 if not min(u,v,w) else 2
        counts[k]+=factor
        sums[k]+=factor*(u*a[2]+v*b[2]+w*c[2]-d*p[2])**2
    return (Fraction(sums[0],2*d*d),Fraction(sums[1],2*d*d),counts,
            min(angle(a,b,c),angle(b,c,a),angle(c,a,b)))


def fills(P,sc):
    # Lower split index breaks exact ties. Use the Delaunay fill itself
    # whenever its training objective already attains the optimum.
    @lru_cache(None)
    def solve(i,j,dt):
        if i+1==j:return 0,()
        best=None
        for k in range(i+1,j):
            t=(i,k,j)
            if dt and any(incircle(P[i],P[k],P[j],p)>0 for p in P):continue
            l,lt=solve(i,k,dt)
            r,rt=solve(k,j,dt)
            item=l+r+sc[t][0],(t,)+lt+rt
            if best is None or (not dt and item[0]<best[0]):best=item
        assert best is not None
        return best
    m=len(P)
    a,s=solve(0,m-1,True)
    b,t=solve(0,m-1,False)
    assert b<=a
    return edges(s,m),edges(s if a==b else t,m)


def bfs(m,s,t,cap=None):
    """Minimize flips preserving all common edges, in increasing removed-edge order."""
    lock=s&t
    pred={s:None}
    q=deque([s])
    while t not in pred:
        current=q.popleft()
        for nxt,old,new in ex.neighbors(m,current):
            if old in lock or nxt in pred:continue
            if cap and any(x>h for x,h in zip(levels(nxt,m-1),cap)):continue
            pred[nxt]=current,old,new
            q.append(nxt)
    path=[]
    v=t
    while v!=s:
        v,old,new=pred[v]
        path.append((old,new))
    return path[::-1]


def fmt(x):return format(float(x),'.9f')
def arcset(ds):return ' '.join(f'{a}-{b}' for a,b in sorted(ds))
def seq(xs):return ' '.join(map(str,xs))


def cavity(i,P,center,z,rec,paths,writer):
    m=len(P)
    obs=samples(P,center,z)
    test=sum(held for _,held in obs)
    train=len(obs)-test
    sc={ids:score_triangle(P,ids,obs) for ids in combinations(range(m),3)}
    S,T=fills(P,sc)
    @lru_cache(None)
    def quality(tris):
        vals=[sc[t] for t in tris]
        assert [sum(v[2][k] for v in vals) for k in range(2)]==[2*train,2*test]
        return sum(v[0] for v in vals),sum(v[1] for v in vals),min(v[3] for v in vals)
    s0,s1,sa=quality(tuple(sorted(dual_visits(m,S)[0])))
    t0,t1,ta=quality(tuple(sorted(dual_visits(m,T)[0])))
    rec.update(status='changed' if S!=T else 'same',train=train,test=test,
               start=arcset(S),target=arcset(T),locked=len(S&T),missing=len(T-S),
               train_sse_start=fmt(s0),train_sse_target=fmt(t0),
               test_sse_start=fmt(s1),test_sse_target=fmt(t1),
               angle_start=fmt(sa),angle_target=fmt(ta))
    if S==T:return
    assert t0<s0
    for j in range(m):
        # Old vertex j becomes vertex 0, so the base is old (j-1,j).
        def relabel(arcs):return frozenset(tuple(sorted(((a-j)%m,(b-j)%m))) for a,b in arcs)
        s,t=relabel(S),relabel(T)
        lock,budget,route=compile_plan(tree(s,m-1),tree(t,m-1))
        cap=[max(x,y)+1 for x,y in zip(levels(s,m-1),levels(t,m-1))]
        assert budget==cap and lock==s&t
        methods={'shortest':bfs(m,s,t),'capped':bfs(m,s,t,cap),'planned':route}
        assert len(methods['shortest'])<=len(methods['capped'])<=len(route)
        for name,moves in methods.items():
            h=max(cap)-1
            hi=extra=0
            worst_train=worst_test=0
            theta=180
            current=set(s)
            for step,move in enumerate([None]+moves):
                if move:
                    old,new=move
                    assert old in current and old not in lock and new not in current
                    a,b=old
                    adj=ex.links(list(range(m)),current)
                    assert tuple(sorted(adj[a]&adj[b]))==new
                    current.remove(old)
                    current.add(new)
                tris,d=dual_visits(m,current)
                original=tuple(sorted(tuple(sorted((v+j)%m for v in tri)) for tri in tris))
                tr,te,ang=quality(original)
                hi=max(hi,max(d))
                extra=max(extra,max(x-y+1 for x,y in zip(d,cap)))
                worst_train=max(worst_train,tr)
                worst_test=max(worst_test,te)
                theta=min(theta,ang)
                writer.writerow((i,j,name,step,*((*old,*new) if move else ('',)*4),
                                 seq(d),fmt(tr),fmt(te),fmt(ang)))
            assert current==t
            if name!='shortest':assert extra<=1
            paths.append(dict(vertex=i,entry=j,method=name,degree=m,locked=len(lock),flips=len(moves),
                              endpoint_max=h,peak=hi,exit_extra=extra,peak_train_sse=fmt(worst_train),
                              peak_test_sse=fmt(worst_test),min_angle=fmt(theta),
                              training_overshoot=int(worst_train>max(s0,t0)),
                              held_out_overshoot=int(worst_test>max(s1,t1)),
                              angle_drop=int(theta+1e-10<min(sa,ta))))


def dump(records):
    f=io.StringIO()
    writer=csv.DictWriter(f,list(dict.fromkeys(k for row in records for k in row)),lineterminator='\n')
    writer.writeheader()
    writer.writerows(records)
    return f.getvalue().encode('ascii')


def summary(cases,paths):
    counts=Counter(x['status'] for x in cases)
    eligible=[x for x in cases if x['status'] in ('same','changed')]
    changed=[x for x in eligible if x['status']=='changed']
    lines=['sampled '+str(len(cases)),'hull '+str(counts['hull']),
           'interior '+str(len(cases)-counts['hull']),'nonconvex_or_flat '+str(counts['ineligible']),
           'eligible '+str(len(eligible)),'same '+str(counts['same']),'changed '+str(len(changed)),
           'changed_with_lock '+str(sum(x['locked']>0 for x in changed)),
           'degree eligible changed']
    for k in sorted(set(x['degree'] for x in eligible)):
        lines.append(seq([k,*[sum(x['degree']==k for x in rows) for rows in (eligible,changed)]]))
    for suffix in ['start','target']:
        rmse=math.sqrt(sum(float(x['test_sse_'+suffix]) for x in changed)/sum(x['test'] for x in changed))
        lines.append('changed_test_rmse_'+suffix+' '+fmt(rmse))
    lines.append('changed_test_nodes '+str(sum(x['test'] for x in changed)))
    lines.append('method entries flips one_flip cap_failures exit_failures max_exit_extra train_overshoot test_overshoot angle_drop test_worst_rmse')
    for method in ('shortest','capped','planned'):
        runs=[x for x in paths if x['method']==method]
        worst=math.sqrt(sum(float(x['peak_test_sse']) for x in runs)/sum(cases[x['vertex']]['test'] for x in runs))
        lines.append(seq([method,len(runs),sum(x['flips'] for x in runs),sum(x['flips']==1 for x in runs),
                          sum(x['peak']>x['endpoint_max']+1 for x in runs),
                          sum(x['exit_extra']>1 for x in runs),max(x['exit_extra'] for x in runs),
                          *[sum(x[k] for x in runs) for k in ('training_overshoot','held_out_overshoot','angle_drop')],fmt(worst)]))
    return '\n'.join(lines)+'\n'


def main():
    if not __debug__:raise RuntimeError('Keep assertions enabled.')
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--write',action='store_true')
    cli.add_argument('--rebuild',action='store_true',help='use SciPy to generate the initial triangulation')
    args=cli.parse_args()
    def save(name,content):
        path=HERE/name
        if args.write:
            path.write_bytes(gzip.compress(content,compresslevel=6,mtime=0) if name.endswith('.gz') else content)
        stored=path.read_bytes()
        assert (gzip.decompress(stored) if name.endswith('.gz') else stored)==content,name
    z,pts=load()
    rings,hull,faces=triangulate(pts,args.rebuild)
    save('nodes.csv',dump([dict(id=i,col=x//4,row=y//(-5),z=h) for i,(x,y,h) in enumerate(pts)]))
    save('triangles.csv',dump([dict(a=a,b=b,c=c) for a,b,c in faces]))
    cases,paths=[],[]
    out=io.StringIO()
    writer=csv.writer(out,lineterminator='\n')
    writer.writerow('vertex entry method step old_a old_b new_a new_b visits train_sse test_sse min_angle'.split())
    for i in range(N):
        rec=dict(vertex=i,status='hull')
        cases.append(rec)
        if i in hull:continue
        r=rings[i]
        assert set(r)==set(r.values())
        order=[min(r)]
        while len(order)<len(r):order.append(r[order[-1]])
        assert r[order[-1]]==order[0] and len(set(order))==len(r)
        rec.update(status='ineligible',ring=seq(order),degree=len(r))
        P=[pts[v] for v in order]
        if not all(orient(P[j-2],P[j-1],P[j])>0 for j in range(len(P))):continue
        assert all(orient(P[j-1],P[j],q)>0 for j in range(len(P)) for q in P if q not in (P[j-1],P[j]))
        cavity(i,P,pts[i],z,rec,paths,writer)
    save('cavities.csv',dump(cases))
    save('paths.csv',dump(paths))
    save('states.csv.gz',out.getvalue().encode('ascii'))
    report=summary(cases,paths)
    save('summary.txt',report.encode('ascii'))
    print(report,end='')


if __name__=='__main__':main()
