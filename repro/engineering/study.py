"""Replay old and new update policies against per-exit and whole-mesh limits."""
from pathlib import Path
import csv, gzip, sys, io
from itertools import combinations
from collections import defaultdict
import fan, whole, band
HERE = Path(__file__).resolve().parent
OLD = HERE.parent/'traversal'
sys.path.insert(0,str(OLD))
import experiment as ex, robustness
from experiment import levels, boundary, pp

def schedule(n, fixed, start, end, w):
    # Only diagonal sets are used to recover cells and attachment order.
    def branch(a, b):
        children = [(u, v) for u, v in sorted(fixed) if a <= u < v <= b and (a, b) != (u, v)]
        cuts = [(u, v) for u, v in children if not any(
            x <= u and y >= v and (x, y) != (u, v) for x, y in children)]
        vertices = [j for j in range(a, b+1) if not any(x < j < y for x, y in cuts)]
        inside = set(combinations(vertices, 2)) - boundary(vertices)
        before, after = [], []
        for u, v in cuts:
            def height(edges):
                ds = {(i-u, j-u) for i, j in edges if u <= i < j <= v and (u, v) != (i, j)}
                return max(x+w[u+i] for i,x in enumerate(levels(ds, v-u)))
            tasks = before if height(start) > height(end) else after
            tasks.extend(branch(u, v))
        return before + [(vertices, start & inside, end & inside)] + after
    tasks = branch(0, n)
    assert len(tasks) == len(fixed) + 1
    assert all(len(s) == len(t) == len(v)-3 for v, s, t in tasks)
    return tasks


def plan(s,t,fixed,w,choose=band.band_pivot,verify=False):
    """Shorten a weighted witness one cell at a time, retaining its cell order."""
    n=len(w)
    src,dst=pp.diagonals(s),pp.diagonals(t)
    h=max(pp.cost(s,w),pp.cost(t,w))+1
    witness=list(pp.flips(whole.transform(s,t,fixed,w)))
    current=src.copy()
    route,parts=[],[]
    accepted=0
    for vertices,a,b in schedule(n,fixed,src,dst,w):
        if a==b:
            continue
        active=set(combinations(vertices,2))-boundary(vertices)
        assert current & active == a
        oldpart=[m for m in witness if m[0] in active]
        parts.extend(oldpart)
        target=(current-a)|b
        # Remove local diagonals. Each local exit inherits all other depths.
        d=levels(current-a,n)
        z=[max(w[i]+d[i]-1 for i in range(u,v)) for u,v in zip(vertices,vertices[1:])]
        for endpoint in (current,target):
            assert max(x+y for x,y in zip(levels(endpoint,n),w)) < h
        result=choose(vertices,a,b,z,h)
        if verify: assert result==fan.choose_pivot(vertices,a,b,z,h)
        if result and result[1] < len(oldpart):
            part=fan.through_fan(vertices,a,b,result[0])
            assert len(part)==result[1]
            route.extend(part)
            accepted+=1
        else:
            route.extend(oldpart)
        current=target
    assert current==dst and parts==witness
    assert len(route)<=len(witness)
    return route,len(witness),accepted


def table(name):
    with open(OLD/name,newline='') as f:
        yield from csv.DictReader(f)


def prior(prefix,method):
    base='alternative-' if method=='guarded' else ''
    traces=defaultdict(list)
    with gzip.open(OLD/(prefix+base+'states.csv.gz'),'rt') as f:
        for x in csv.DictReader(f):
            if x['run_id'].endswith('-1-'+method):
                traces[x['run_id']].append(bytes.fromhex(x['inside_hex']))
    return traces


def metric(case,policy,counts,ext,quality,kept,witness='',accepted=''):
    limit=[max(x,y) for x,y in zip(counts[0],counts[-1])]
    b=max(limit)
    full=lambda u:max(a+c for a,c in zip(u,ext))
    B=full(limit)
    breach=[max(x-y for x,y in zip(row,limit)) for row in counts]
    anyexit=sum(x>1 for x in breach)
    over=[any(row[i]>x+1 for row in counts) for i,x in enumerate(limit)]
    return dict(case=case,policy=policy,n=len(ext),flips=len(counts)-1,obligatory=kept,
                b=b,B=B,local_extra=max(map(max,counts))-b,full_extra=max(map(full,counts))-B,
                exit_extra=max(breach),affected_exits=sum(over),bad_exit_states=anyexit,
                queries=len(ext)*len(counts),quality_min=quality,
                witness_flips=witness,fan_stages=accepted)


def measure():
    results=[]
    data=io.StringIO()
    out=csv.writer(data,lineterminator='\n')
    out.writerow('run_id step removed_a removed_b added_a added_b peak inside_hex'.split())
    for prefix in ('','robustness-'):
        ref=prior(prefix,'guarded')
        initial=prior(prefix,'protected')
        old={r['run_id']:r for r in table(prefix+'runs.csv')}
        for row in table(prefix+'alternatives.csv'):
            if row['method']!='guarded': continue
            case=row['run_id'].removesuffix('-guarded')
            n,model,seed=int(row['n']),row['model'],int(row['seed'])
            p=ex.coordinates(n,seed,1)
            if prefix:
                fixed=robustness.sample(seed)
                s,t=robustness.endpoints(model,seed,fixed)
            else:
                s,t,fixed=ex.instance(n,model,seed)
            start,end=pp.diagonals(s),pp.diagonals(t)
            limit=[max(x,y) for x,y in zip(levels(start,n),levels(end,n))]
            b=max(limit)
            ext=bytes.fromhex(row['outside_hex'])
            for policy,source,item in [('protected',initial,old[case+'-protected']),('guarded',ref,row)]:
                vec=source[item['run_id']]
                assert (tuple(vec[0]),tuple(vec[-1]))==(levels(start,n),levels(end,n))
                assert len(vec)==int(item['flips'])+1 and item['outside_hex']==ext.hex()
                results.append(metric(case,policy,vec,ext,item['quality_min'],len(fixed)))
            common=start&end
            weights=[b-d for d in limit]
            for policy,w,locks in [('local',[0]*n,fixed),('joint',whole.both_weights(s,t,ext),fixed),
                                   ('individual',weights,fixed),('common_local',[0]*n,common),
                                   ('common_joint',whole.both_weights(s,t,ext),common),('common_individual',weights,common)]:
                moves,before,accepted=plan(s,t,locks,w,verify=True)
                vec=[]
                class Writer:
                    def writerow(self,row):
                        out.writerow(row)
                        vec.append(bytes.fromhex(row[-1]))
                info=ex.replay(p,n,locks,start,end,b,moves,case+'-'+policy,Writer())
                assert info['outside_hex']==ext.hex()
                result=metric(case,policy,vec,ext,info['quality_min'],len(locks),before,accepted)
                assert result['local_extra']<=1
                if policy.endswith('joint') or policy.endswith('individual'): assert result['full_extra']<=1
                if policy.endswith('individual'): assert result['exit_extra']<=1
                results.append(result)
    assert len(results)==1632 and len(set(x['case'] for x in results))==204
    return results,data.getvalue().encode()


def summary(results):
    lines=['stratum policy pairs flips local_fail mesh_fail exit_fail max_exit_extra affected_exits bad_exit_states queries']
    for group in ('main','layouts','total','swap'):
        for name in dict.fromkeys(x['policy'] for x in results):
            r=[x for x in results if x['policy']==name and
               ((group=='swap')==('-swap-' in x['case'])) and (group in ('total','swap') or (int(x['case'].split('-')[2])>=20)==(group=='layouts'))]
            lines.append(' '.join(map(str,[group,name,len(r),sum(x['flips'] for x in r),
                *[sum(x[k]>1 for x in r) for k in ('local_extra','full_extra','exit_extra')],
                max(x['exit_extra'] for x in r),
                *[sum(x[k] for x in r) for k in ('affected_exits','bad_exit_states','queries')]])))
    return '\n'.join(lines)+'\n'


if __name__=='__main__':
    if not __debug__: raise RuntimeError('Assertions must be enabled')
    rows,data=measure()
    csvfile=io.StringIO()
    w=csv.DictWriter(csvfile,fieldnames=rows[0].keys(),lineterminator='\n')
    w.writeheader()
    w.writerows(rows)
    report=summary(rows)
    print(report,end='')
    for name,content in [('states.csv.gz',data),('runs.csv',csvfile.getvalue().encode()),('summary.txt',report.encode())]:
        path=HERE/'results'/name
        if '--write' in sys.argv:
            if name.endswith('gz'): path.write_bytes(gzip.compress(content,compresslevel=6,mtime=0))
            else: path.write_bytes(content)
        else:
            verify=path.read_bytes()
            if name.endswith('gz'): verify=gzip.decompress(verify)
            assert verify==content
