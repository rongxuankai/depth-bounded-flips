"""Independent enumeration via unique ordered shapes and breadth-first search."""
from collections import deque
from functools import lru_cache
from pathlib import Path
import json, sys
if not __debug__: raise RuntimeError('Do not pass -O.')
@lru_cache(None)
def shapes(h):
    if h==0:return ('.',)
    c=shapes(h-1)
    return ('.',)+tuple((l,r) for l in c for r in c)
def size(s):
    return 1 if s=='.' else size(s[0])+size(s[1])
def turns(s):
    if s=='.':return
    a,b=s
    if a!='.':yield a[0],(a[1],b)
    if b!='.':yield (a,b[0]),b[1]
    for x in turns(a):yield x,b
    for y in turns(b):yield a,y
def solve(h):
    by={}
    for s in shapes(h):by.setdefault(size(s),[]).append(s)
    ds=[]
    for n in range(1,2**h+1):
        group=by[n];ix={t:i for i,t in enumerate(group)}
        g=[[ix[u] for u in turns(s) if u in ix] for s in group]
        assert all(i in g[j] for i,a in enumerate(g) for j in a)
        D=c=0; seen=set()
        for v in range(len(group)):
            if v not in seen:c+=1
            d={v:0};q=deque([v])
            while q:
                a=q.popleft()
                for w in g[a]:
                    if w not in d:d[w]=d[a]+1;q.append(w)
            D=max(D,max(d.values()));seen.update(d)
        assert min(n//3,2**h-n)<=D<=min(60000*n,40000*(2**h-n))
        ds.append(dict(h=h,n=n,trees=len(group),components=c,diameter=D))
    return ds
def main():
    out={'enumeration':{str(h):solve(h) for h in range(5)}}
    for h,ls in out['enumeration'].items():print('h =',h,' D(n) =',[v['diameter'] for v in ls])
    # At h>=5 and 0<=deficit<=7 the split is fixed.
    # This recurrence uses exact capped diameters from the h=4 enumeration.
    rows={'4':[v['diameter'] for v in out['enumeration']['4'][-8:][::-1]]}
    for h in range(5,13):
        v=rows[str(h-1)]
        rows[str(h)]=[max(v[j]+v[t-j] for j in range(t+1)) for t in range(8)]
    out['recurrence']=rows
    print('Columns denote deficits 0..7',rows)
    p=Path(__file__).with_name('diameters.json')
    if '--record' in sys.argv:p.write_text(json.dumps(out,indent=2)+'\n')
    else:assert json.loads(p.read_text())==out
if __name__=='__main__':main()
