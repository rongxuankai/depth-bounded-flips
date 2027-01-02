"""Check every new exchange against the saved geometric state vectors.

Test the reverse of each serialized change with two stricter policies.
On a rejected exchange check that the guard did not mutate its input.
"""
import csv,gzip,json,sys
from itertools import groupby
from online import Guard,compile_plan
from study import OLD,HERE,table,levels,pp

def main():
    assert __debug__
    raw={}
    ext={}
    for prefix in ('','robustness-'):
        with open(OLD/(prefix+'inputs.jsonl')) as f:
            for line in f:
                item=json.loads(line)
                if item['stretch']!=1: continue
                case='-'.join(str(item[x]) for x in ['n','model','seed','stretch'])
                raw[case]=item
        for r in table(prefix+'alternatives.csv'):
            if r['method']=='guarded':ext[r['run_id'].removesuffix('-guarded')]=bytes.fromhex(r['outside_hex'])
    assert len(ext)==204
    rows={x['case']+'-'+x['policy']:x for x in csv.DictReader(open(HERE/'results'/'runs.csv'))}
    paths=steps=checks=rejects=0
    with gzip.open(HERE/'results'/'states.csv.gz','rt') as f:
        for rid,group in groupby(csv.DictReader(f),lambda r:r['run_id']):
            paths+=1
            row=rows[rid]
            case,policy=row['case'],row['policy']
            data=raw[case]
            start,end,fixed=({tuple(e) for e in data[k]} for k in ('start','end','fixed'))
            lock=start&end if policy.startswith('common') else fixed
            n=data['n']
            b,B=int(row['b']),int(row['B'])
            def budgets(name):
                if name.endswith('local'):return [b+1]*n
                if name.endswith('joint'):return [min(b+1,B+1-x) for x in ext[case]]
                return [max(x,y)+1 for x,y in zip(levels(start,n),levels(end,n))]
            caps=budgets(policy)
            guard=Guard(start,lock,caps)
            for j,r in enumerate(group):
                assert int(r['step'])==j
                d=bytes.fromhex(r['inside_hex'])
                if j:
                    old,new=[(int(r[k+'_a']),int(r[k+'_b'])) for k in ('removed','added')]
                    assert guard.try_flip(old,new)
                    steps+=1
                assert guard.index.peak==max(x-h for x,h in zip(d,caps))<=0
                assert tuple(d)==levels(guard.current,n)
                # Every legal reverse step must have its four sides and respect locks.
                if j:
                    blocked=Guard(guard.current,lock|{new},caps)
                    assert not blocked.try_flip(new,old) and blocked.current==guard.current
                    # Budget exactly the present depths, so the inverse would increase a saturated exit.
                    strict=Guard(guard.current,lock,d)
                    before=strict.index.maximum.copy(),strict.index.lazy.copy()
                    assert not strict.try_flip(new,old) and strict.current==guard.current
                    assert before==(strict.index.maximum,strict.index.lazy)
                    rejects+=2
                checks+=n
            assert guard.current==end and j==int(row['flips'])
    assert paths==6*204
    # An exchange blocked by an unseen shortcut and a complete API example.
    g=Guard({(0,2),(0,3)},set(),[8]*4)
    assert not g.try_flip((0,2),(1,4))
    for s,t in [(((0,1),(2,3)),(0,((1,2),3))),((((0,1),2),(3,4)),((0,1),(2,(3,4))))]:
        for exterior in [None,list(range(len(pp.leaves(s))))]:
            lock,caps,moves=compile_plan(s,t,exterior)
            g=Guard(pp.diagonals(s),lock,caps)
            for m in moves: assert g.try_flip(*m)
            assert g.current==pp.diagonals(t)
    return f'paths={paths} accepted={steps} rejected_controls={rejects} exit_counts={checks}\n'

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled.')
    msg=main()
    ref=HERE/'results'/'monitor.txt'
    if '--write' in sys.argv: ref.write_text(msg)
    else:assert ref.read_text()==msg
    print(msg,end='')
