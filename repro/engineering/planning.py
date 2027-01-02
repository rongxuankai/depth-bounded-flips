"""Time construction of entire flip lists. No I/O or independent geometry replay."""
import csv,sys,random
from statistics import median
from itertools import combinations
from time import perf_counter_ns
from study import plan,ex,pp,robustness,whole,HERE,table
from bench import sorted_pruned


def guarded(s,t,fixed):
    # Original stage policy. Omit recording candidates and independent
    # audit of protected path. Every fan is constructed and evaluated.
    path=list(pp.flips(pp.transform(s,t,fixed)))
    n=len(pp.leaves(s))
    src,dst=pp.diagonals(s),pp.diagonals(t)
    current=set(src)
    cap=max(pp.cost(s),pp.cost(t))+1
    route=[]
    for v,a,b in ex.schedule(n,fixed,src,dst):
        if a==b: continue
        active=set(combinations(v,2))-ex.boundary(v)
        part=[m for m in path if m[0] in active]
        best=len(part),0,0,-1
        for pivot in v:
            moves=ex.via(v,a,b,None,pivot)
            ds=set(current)
            hi=max(ex.levels(ds,n))
            for move in moves:
                ex.apply(ds,move)
                hi=max(hi,max(ex.levels(ds,n)))
            key=len(moves),1,hi,pivot
            if hi<=cap and key<best:
                best,part=key,moves
        route.extend(part)
        current=(current-a)|b
    return route

def planner(method,s,t,fixed,ext):
    if method=='guarded': return guarded(s,t,fixed)
    if method=='local': return plan(s,t,fixed,[0]*len(ext))[0]
    common=pp.diagonals(s)&pp.diagonals(t)
    w=whole.both_weights(s,t,ext)
    if method=='sorted_joint': return plan(s,t,common,w,choose=sorted_pruned)[0]
    if method=='common_joint':return plan(s,t,common,w)[0]
    raise ValueError(method)

METHODS=['guarded','local','sorted_joint','common_joint']
TRIALS=5

def cases():
    # First four seeds per size, endpoint model and layout family.
    for prefix in ('','robustness-'):
        for row in table(prefix+'alternatives.csv'):
            if row['method']!='guarded' or row['model']=='swap':continue
            seed=int(row['seed'])
            if seed%20>=4:continue
            n,model=int(row['n']),row['model']
            if prefix:
                f=robustness.sample(seed)
                s,t=robustness.endpoints(model,seed,f)
            else:s,t,f=ex.instance(n,model,seed)
            yield row['run_id'].removesuffix('-guarded'),(s,t,f,bytes.fromhex(row['outside_hex']))


def measure():
    order=random.Random(562)
    items=list(cases())
    order.shuffle(items)
    rows=[]
    for case,args in items:
        warm={name:planner(name,*args) for name in METHODS}
        assert warm['sorted_joint']==warm['common_joint']
        for rep in range(TRIALS):
            names=METHODS.copy()
            order.shuffle(names)
            for position,method in enumerate(names):
                tic=perf_counter_ns()
                path=planner(method,*args)
                dt=perf_counter_ns()-tic
                assert path==warm[method]
                rows.append(dict(case=case,trial=rep,order=position,method=method,flips=len(path),ns=dt))
    return rows

def report(rows):
    gold={(r['case'],r['policy']):int(r['flips']) for r in csv.DictReader(open(HERE/'results'/'runs.csv'))}
    observed={}
    expected={name for name,_ in cases()}
    assert len(expected)==40
    used=set()
    for r in rows:
        name=r['method']
        key=(r['case'],name)
        i=int(r['trial'])
        assert name in METHODS and r['case'] in expected and 0<=i<TRIALS
        assert int(r['flips'])==gold[(r['case'],'common_joint' if name=='sorted_joint' else name)]
        assert int(r['ns'])>0 and (key,i) not in used
        used.add((key,i))
        observed.setdefault(key,[]).append(int(r['ns']))
    assert len(used)==40*TRIALS*len(METHODS)
    m={k:median(v)/1e6 for k,v in observed.items()}
    out=['n pairs '+' '.join(x+'_ms' for x in METHODS)+' guarded_over_joint sorted_over_joint']
    for n in [16,32,64,96,'all']:
        group=[x for x in expected if n=='all' or int(x.split('-')[0])==n]
        times=[median(m[x,y] for x in group) for y in METHODS]
        ratios=[median(m[x,y]/m[x,'common_joint'] for x in group) for y in ('guarded','sorted_joint')]
        out.append(f'{n} {len(group)} '+' '.join(f'{v:.4f}' for v in times+ratios))
    return '\n'.join(out)+'\n'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    ref=HERE/'results'/'planning.csv'
    summary=HERE/'results'/'planning.txt'
    if '--write' in sys.argv:
        rows=measure()
        result=report(rows)
        with open(ref,'w',newline='') as f:
            w=csv.DictWriter(f,fieldnames=rows[0].keys(),lineterminator='\n')
            w.writeheader()
            w.writerows(rows)
        summary.write_text(result)
    else:
        with open(ref,newline='') as f:result=report(list(csv.DictReader(f)))
        assert summary.read_text()==result
    print(result,end='')
