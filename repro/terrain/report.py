"""Reconstruct the paper's two terrain comparisons from the stored CSV files."""
from pathlib import Path
import csv
base = Path(__file__).resolve().parent

def table(path):
    with path.open(newline='') as f:
        yield from csv.DictReader(f)

def cavity_stats():
    data = {}
    for row in table(base.parent/'survey'/'paths.csv'):
        key = row['vertex'],row['entry']
        cases = data.setdefault(key,{})
        assert row['method'] not in cases
        cases[row['method']] = row
    selected, gaps, cost, overshoot = [], [], 0, []
    for key,cases in data.items():
        exact,plan,plain = [cases[k] for k in ('capped','planned','shortest')]
        assert int(plan['exit_extra'])<=1 and int(exact['exit_extra'])<=1
        best = int(exact['flips'])
        gap = int(plan['flips'])-best
        assert gap in (0,1) and best-int(plain['flips']) in (0,1)
        gaps.append(gap)
        if int(exact['locked']) and best>=2:
            selected.append((key[0],gap))
        cost += best>int(plain['flips'])
        if int(plan['held_out_overshoot']):
            overshoot.append(key[0])
    assert (len(gaps),gaps.count(0),cost)==(8870,8838,7)
    assert (len(overshoot),len(set(overshoot)))==(814,167)
    assert (len({v for v,d in selected}),len(selected),sum(d for v,d in selected))==(427,2860,9)
    print('All entries, optimal, optimum increased:',len(gaps),gaps.count(0),cost)
    print('Common diagonal and at least two flips, optimal, one extra:',
          len(selected),sum(d==0 for v,d in selected),sum(d for v,d in selected))
    print('Test overshoots, affected cavities:',len(overshoot),len(set(overshoot)))

def patch_stats():
    rows=list(table(base/'runs.csv'))
    def group(method):
        q=[r for r in rows if r['method']==method]
        assert len({r['case'] for r in q})==len(q)==112
        return q
    print('Table 5: method flips loss patch whole individual')
    totals={}
    for method in ('lawson','open','locked','joint_offer','individual_offer'):
        q=group(method)
        totals[method]=sum(int(r['flips']) for r in q)
        print(method,totals[method],sum(int(r['lost'])>0 for r in q),
              *[sum(int(r[name+'_extra'])>1 for r in q) for name in ('local','full','exit')])
    by = {method:{r['case']:r for r in group(method)}
          for method in ('open','locked','lawson','joint_offer','individual_offer','joint','individual')}
    ids = set(by['open'])
    assert all(set(item)==ids for item in by.values())
    def n(method,key,col='flips'):
        return int(by[method][key][col])
    def comparison(left,right,keys):
        changes=[n(left,k)-n(right,k) for k in keys]
        return (sum(n(left,k) for k in keys),sum(n(right,k) for k in keys),
                sum(x<0 for x in changes),changes.count(0),sum(x>0 for x in changes))
    common={k for k in ids if n('open',k,'common')>0}
    assert len(common)==106
    for k in ids:
        assert all(len({n(m,k,c) for m in by})==1 for c in ('b','B','common','stable'))
        assert n('locked',k)<n('open',k) if k in common else n('locked',k)==n('open',k)
    paired=comparison('locked','open',ids)
    assert paired==(3322,4862,106,6,0)
    print('Locked vs open (flips, flips, shorter, tied, longer):',*paired)
    print('Reduction in total flips: %.1f%%' % (100*(1-paired[0]/paired[1])))
    eligible={k for k in ids if max(n('lawson',k,'local_extra'),n('lawson',k,'full_extra'))<=1}
    assert all(max(n('joint_offer',k,'local_extra'),n('joint_offer',k,'full_extra'))<=1 for k in ids)
    baseline=comparison('joint_offer','lawson',eligible)
    assert len(eligible)==82 and baseline==(2095,2303,49,32,1)
    print('Joint vs reversed Lawson where both satisfy both caps:',len(eligible),*baseline)
    for m in ('joint','individual'):
        result=comparison(m+'_offer',m,ids)
        assert result[-1]==0
        print('With vs without Lawson candidates, '+m+':',*result)
    shared=sum(n('open',k,'stable')>0 for k in ids)
    interrupted=sum(n('open',k,'erased')>0 for k in ids)
    assert (shared,interrupted)==(101,92) and all(not n('locked',k,'erased') for k in ids)
    print('Shared face present, then interrupted:',shared,interrupted)
    print('Joint paths losing angle:',sum(float(r['angle_min'])+1e-6<float(r['angle_ends']) for r in group('joint_offer')))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Keep assertions enabled')
    cavity_stats()
    patch_stats()
