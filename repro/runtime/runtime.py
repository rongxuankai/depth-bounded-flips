"""Rebuild the C++ replay and check all structural results before summarizing."""
import argparse
import csv
import gzip
import io
import json
from itertools import groupby
from pathlib import Path
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

HERE=Path(__file__).resolve().parent
ENG=HERE.parent/'engineering'
OLD=ENG/'repro'/'traversal'
if not OLD.is_dir():
    OLD=HERE.parent/'traversal'
REPS=7
SLOTS=65
POLICIES=('guarded','common_joint','common_individual')
KEYS='case policy n m rep mode updates index_bytes queries visits99 visits_max'.split()

def pre(n,ds):
    e={tuple(p) for p in ds}|{(i,i+1) for i in range(n)}
    def rec(a,b):
        if a+1<b:
            c,=(i for i in range(a+1,b) if (a,i) in e and (i,b) in e)
            yield c
            yield from rec(a,c)
            yield from rec(c,b)
    return list(rec(0,n))

def dump(file):
    inputs={}
    ext={}
    for prefix in ('','robustness-'):
        with open(OLD/(prefix+'inputs.jsonl')) as r:
            for text in r:
                x=json.loads(text)
                if x['stretch']!=1 or x['model']=='swap':continue
                name='-'.join(str(x[k]) for k in ['n','model','seed','stretch'])
                inputs[name]=x
        with open(OLD/(prefix+'alternatives.csv')) as r:
            for x in csv.DictReader(r):
                if x['method']=='guarded':
                    ext[x['run_id'].removesuffix('-guarded')]=bytes.fromhex(x['outside_hex'])
    assert len(inputs)==200
    with open(ENG/'results'/'runs.csv') as f:
        rows={r['case']+'-'+r['policy']:r for r in csv.DictReader(f)}
    files=[OLD/(prefix+'alternative-states.csv.gz') for prefix in ('','robustness-')]
    files.append(ENG/'results'/'states.csv.gz')
    records={}
    for path in files:
        with gzip.open(path,'rt') as f:
            for uid,group in groupby(csv.DictReader(f),lambda x:x['run_id']):
                if uid not in rows:continue
                r=rows[uid]
                if r['policy'] not in POLICIES or r['case'] not in inputs:continue
                states=[]
                for j,u in enumerate(group):
                    assert j==int(u['step'])
                    d=bytes.fromhex(u['inside_hex'])
                    op=[]
                    if j:
                        old,new=[(int(u[k+'_a']),int(u[k+'_b'])) for k in ('removed','added')]
                        a,b,c,z=sorted(old+new)
                        assert {old,new}=={(a,c),(b,z)} and a<b<c<z
                        op=[a,b,c,z,int(old==(a,c))]
                    states.append((op,d))
                assert len(states)==int(r['flips'])+1
                records[r['case'],r['policy']]=states
    assert len(records)==600
    ordered=sorted(records)
    # Explicit stable permutation shared between measurements.
    from random import Random
    Random(4239).shuffle(ordered)
    for case,policy in ordered:
        states=records[case,policy]
        x=inputs[case];n=x['n']
        r=rows[case+'-'+policy]
        cap=[int(r['b'])+1]*n
        if policy=='common_joint':
            cap=[min(c,int(r['B'])+1-v) for c,v in zip(cap,ext[case])]
        if policy=='common_individual':
            cap=[max(a,b)+1 for a,b in zip(states[0][1],states[-1][1])]
        print(case,policy,n,len(states)-1,file=file)
        print(*pre(n,x['start']),*pre(n,x['end']),*ext[case],*cap,file=file)
        for op,d in states:print(*op,*d,file=file)

def run():
    with TemporaryDirectory() as tmp:
        exe=Path(tmp)/'runtime'
        inp=Path(tmp)/'input'
        subprocess.run(['g++','-std=c++17','-O3','-Wall','-Wextra','-Werror',
                        HERE/'runtime.cpp','-o',exe],check=True)
        with open(inp,'w') as f:dump(f)
        with open(inp) as f:
            ret=subprocess.run([exe],stdin=f,capture_output=True,text=True)
        if ret.returncode:raise RuntimeError(ret.stderr)
        return ret.stdout

def clean(text):
    rows=list(csv.DictReader(io.StringIO(text)))
    assert len(rows)==200*10*REPS
    unique=set()
    for r in rows:
        for k in set(r)-{'case','mode','policy'}:r[k]=int(r[k])
        assert r['elapsed_ns']>0 and 0<=r['rep']<REPS
        assert r['queries']==(SLOTS*r['n'] if r['mode'] in ['plain','shadow'] else 0)
        assert r['queries']==0 or (r['query99_ns']>0 and r['query_total_ns']>0)
        unique.add((r['case'],r['policy'],r['mode'],r['rep']))
    assert len(unique)==len(rows)
    return sorted(rows,key=lambda x:(x['case'],x['policy'],x['mode'],x['rep']))

def summary(text):
    rows=clean(text)
    med={}
    for key,g in groupby(rows,lambda x:(x['policy'],x['mode'],x['case'])):
        a=list(g)
        assert len(a)==REPS
        for k in ('m','visits99','visits_max','queries','index_bytes'):
            assert len({r[k] for r in a})==1
        r=a[0]
        med[key]=dict(n=r['n'],m=r['m'],index_bytes=r['index_bytes'],
                      update_us=median(x['elapsed_ns']/x['updates'] for x in a)/1000,
                      visits99=r['visits99'],visits_max=r['visits_max'],
                      query99_ns=median(x['query99_ns'] for x in a),
                      querymean_ns=median(x['query_total_ns']/max(1,x['queries']) for x in a))
    a=io.StringIO()
    wr=csv.writer(a,lineterminator='\n')
    wr.writerow('n policy mode pairs median_flips median_index_bytes median_update_us median_visits99 median_max_visits median_query99_ns median_mean_query_ns'.split())
    for n in [16,32,64,96,'all']:
        for p in (*POLICIES,'swap'):
            for mode in (['shadow'] if p=='swap' else ['plain','direct','tree']):
                subset=[v for (y,z,_),v in med.items() if p==y and mode==z and (n=='all' or v['n']==n)]
                wr.writerow([n,p,mode,len(subset)]+[round(median(x[k] for x in subset),4)
                   if mode in ('shadow','plain') or k in ('m','index_bytes','update_us')
                   else '' for k in ('m','index_bytes','update_us','visits99','visits_max','query99_ns','querymean_ns')])
    b=io.StringIO()
    out=csv.writer(b,lineterminator='\n')
    out.writerow('left_policy left_mode right_policy right_mode pairs median_left_over_right right_faster'.split())
    pairs=sorted(set(key[2] for key in med))
    assert len(pairs)==200
    for p1,m1,p2,m2 in [('guarded','plain','common_joint','plain'),
                        ('guarded','direct','common_joint','direct'),
                        ('common_joint','plain','swap','shadow'),
                        ('common_joint','tree','common_joint','direct')]:
        ratios=[med[p1,m1,c]['update_us']/med[p2,m2,c]['update_us'] for c in pairs]
        out.writerow([p1,m1,p2,m2,len(ratios),round(median(ratios),5),sum(x>1 for x in ratios)])
    assert sum(r['queries'] for r in rows)==19_801_600
    return a.getvalue(),b.getvalue()

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled.')
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true')
    parser.add_argument('--summary',action='store_true',help='only recompute the summary')
    args=parser.parse_args()
    raw=HERE/'trials.csv'
    agg=HERE/'summary.csv'
    paired=HERE/'paired.csv'
    if args.write and args.summary:parser.error('Choose a single option')
    if not args.summary:
        fresh=run()
        if args.write:
            stats,ratios=summary(fresh)
            raw.write_text(fresh)
            agg.write_text(stats)
            paired.write_text(ratios)
        else:
            for u,v in zip(clean(fresh),clean(raw.read_text())):
                assert all(u[k]==v[k] for k in KEYS)
    result,ratios=summary(raw.read_text())
    assert ratios==paired.read_text()
    assert result==agg.read_text()
    print(ratios,end='')
    print('\n'.join(x for x in result.splitlines() if x.startswith(('n,','all,'))))
