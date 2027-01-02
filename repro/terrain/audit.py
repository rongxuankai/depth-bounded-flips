"""Independent checks of the saved interval data, supports and per-path totals."""
from pathlib import Path
from itertools import groupby,combinations
import csv,gzip,json,math,sys
from collections import Counter
ROOT=Path(__file__).resolve().parent

def edges(row):
    return set(map(tuple,row))

def faces(m,D):
    graph={k:set() for k in range(m)}
    for a,b in D|{(i,i+1) for i in range(m-1)}|{(0,m-1)}:
        graph[a].add(b)
        graph[b].add(a)
    triangles={(i,j,k) for i in graph for j in graph[i] if i<j for k in graph[i]&graph[j] if j<k}
    assert len(triangles)==m-2
    return triangles

def visits(D,n):
    return [1+sum(i<=x<j for i,j in D) for x in range(n)]

def geometry(p,t):
    i,j,k=t
    (a,b),(c,d),(e,f)=[p[h] for h in t]
    signed=(c-a)*(f-b)-(e-a)*(d-b)
    assert signed>0
    def corner(x,y,z):
        return math.degrees(math.atan2(signed,sum((t-u)*(v-u) for t,u,v in zip(x,y,z))))
    return signed,min(corner(p[i],p[j],p[k]),corner(p[j],p[k],p[i]),corner(p[k],p[i],p[j]))

def audit():
    inputs={x['case']:x for x in map(json.loads,(ROOT/'inputs.jsonl').read_text().splitlines())}
    with (ROOT/'runs.csv').open() as src: runs={(r['case'],r['method']):r for r in csv.DictReader(src)}
    assert len(inputs)==112 and len(runs)==784
    totals=Counter()
    angles={}
    with gzip.open(ROOT/'traces.csv.gz','rt') as f:
        for (case,method),states in groupby(csv.DictReader(f),lambda r:(r['case'],r['method'])):
            info=inputs[case]
            n=info['n']
            p=info['coordinates']
            D=edges(info['start'])
            T=edges(info['end'])
            fixed=D&T
            assert fixed==edges(info['fixed'])
            initial=faces(n+1,D)
            target=faces(n+1,T)
            shared=initial&target
            envelope=[max(x,y) for x,y in zip(visits(D,n),visits(T,n))]
            b=max(envelope)
            ext=info['outside']
            B=max(u+v for u,v in zip(envelope,ext))
            seen_lost=set()
            lostfaces=set()
            vals=[]
            triangles=initial
            for j,line in enumerate(states):
                assert int(line['step'])==j
                if j:
                    a,b1,c,d=[int(line[k]) for k in ('remove_a','remove_b','insert_a','insert_b')]
                    assert a<c<b1<d or c<a<d<b1
                    assert (c,d) not in D
                    active={t for t in triangles if a in t and b1 in t}
                    assert len(active)==2 and set.union(*map(set,active))=={a,b1,c,d}
                    D.remove((a,b1))
                    D.add((c,d))
                    triangles=faces(n+1,D)
                counts=visits(D,n)
                assert list(bytes.fromhex(line['depths_hex']))==counts
                assert len(shared-triangles)==int(line['stable_faces_lost'])
                assert len(fixed-D)==int(line['locked_lost'])
                lostfaces.update(shared-triangles)
                seen_lost.update(fixed-D)
                for face in triangles:
                    if (n,face) not in angles:angles[n,face]=geometry(p,face)[1]
                angle=min(angles[n,face] for face in triangles)
                assert abs(float(line['min_angle_deg'])-angle)<1e-7
                vals.append((max(counts)-b,max(x+y for x,y in zip(counts,ext))-B,
                             max(x-y for x,y in zip(counts,envelope)),float(line['rmse']),angle))
            assert D==T
            r=runs.pop((case,method))
            numbers=[n,b,B,j,len(fixed),len(shared),len(seen_lost),len(lostfaces)]+[max(v) for v in list(zip(*vals))[:3]]
            assert numbers==[int(r[k]) for k in 'n b B flips common stable lost erased local_extra full_extra exit_extra'.split()]
            assert abs(float(r['angle_min'])-min(v[4] for v in vals))<1e-7
            assert float(r['rmse_max'])==max(v[3] for v in vals)
            totals['paths']+=1
            totals['states']+=j+1
            totals['walks']+=n*(j+1)
            if method=='open':
                totals['shared_pairs']+=int(bool(shared))
                totals['interrupted_pairs']+=int(bool(lostfaces))
            if method=='locked':assert not lostfaces
    assert not runs
    lines=[' '.join(f'{k}={totals[k]}' for k in sorted(totals))]
    return '\n'.join(lines)+'\n'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    s=audit()
    f=ROOT/'audit.txt'
    if '--write' in sys.argv:f.write_text(s)
    else:assert s==f.read_text()
    print(s,end='')
