"""Paired microbenchmark of weighted fan pivot selection only.

No route construction, mesh work, input generation or output I/O is timed.
Run with --write to replace the reference measurements, or without flags
to validate saved rows and recompute their summaries.
"""
import argparse
import csv
from math import ceil
from pathlib import Path
from random import Random
from statistics import median
from time import perf_counter_ns

from fan import choose_pivot
from band import band_pivot

HERE = Path(__file__).resolve().parent
SIZES = (16, 32, 64, 128, 256, 512, 1024)
FAMILIES = ('balanced', 'uniform', 'fans', 'zigzag')
SEEDS = (721, 722, 723, 724, 725)
REPEATS = 5
NAMES = ('scan', 'sorted', 'full', 'scan_raw', 'sorted_raw', 'band')


def endpoint(n, family, rng, side):
    if family == 'fans':
        pivot = rng.randint(n//8, n//3)
        if side:
            pivot = n-pivot
        return {(min(i,pivot),max(i,pivot)) for i in range(n+1)
                if 1 < abs(i-pivot) < n}
    if family == 'uniform':
        # Remy's random growth algorithm on ordered full binary trees.
        # A selected node retains its index but its contents become a child.
        child = [None]
        for _ in range(n-1):
            i = rng.randrange(len(child))
            j = len(child)
            child.extend((child[i], None))
            child[i] = (j,j+1) if rng.randrange(2) else (j+1,j)
        count = [1]*len(child)
        order = [0]
        for i in order:
            if child[i] is not None:
                order.extend(child[i])
        for i in reversed(order):
            if child[i] is not None:
                a,b = child[i]
                count[i] = count[a]+count[b]
    result = set()
    stack = [(0,n,0)]
    while stack:
        a,b,i = stack.pop()
        if b == a+1:
            continue
        left = right = 0
        if family == 'balanced':
            x = a + rng.randint((b-a+2)//3, 2*(b-a)//3)
        elif family == 'uniform':
            left,right = child[i]
            x = a+count[left]
        else:
            assert family == 'zigzag'
            x = b-1 if (b-a+side)%2 else a+1
        if b-a != n:
            result.add((a,b))
        stack.append((a,x,left))
        stack.append((x,b,right))
    return result


def endpoint_cost(n, arcs, w):
    delta = [0]*(n+1)
    for a,b in arcs:
        delta[a] += 1
        delta[b] -= 1
    value,peak = 1,0
    for i in range(n):
        value += delta[i]
        peak = max(peak, value+w[i])
    return peak


def cases():
    for n in SIZES:
        for family in FAMILIES:
            for seed in SEEDS:
                rng = Random(seed)
                s,t = [endpoint(n, family, rng, i) for i in (0,1)]
                assert len(s) == len(t) == n-2
                w = [rng.randrange(8) for _ in range(n)]
                h = max(endpoint_cost(n,s,w),endpoint_cost(n,t,w))+1
                v = list(range(n+1))
                yield (n,family,seed,'endpoint'), (v,s,t,w,h)
                if family in ('balanced','uniform'):
                    yield (n,family,seed,'relaxed'), (v,s,t,w,max(h,3*n//4+7))
                    yield (n,family,seed,'tight'), (v,s,t,w,max(h,n//2+4))


def scores(v,s,t):
    d = dict.fromkeys(v,0)
    for arcs in (s,t):
        for a,b in arcs:
            d[a] += 1
            d[b] += 1
    return d


def direct(w, k, cutoff):
    """Single-pivot weighted depth. Abort when the candidate cannot win."""
    n = len(w)
    extra = int(k==0 or k==n)
    cutoff += extra
    z = max(w[k-1]+k if k else 0, w[k]+n-k if k<n else 0)
    if z > cutoff:
        return None
    for i in range(k-2,-1,-1):
        x = w[i]+i+2
        if x>z:
            if x>cutoff:
                return None
            z = x
    for i in range(k+1,n):
        x = w[i]+n+1-i
        if x>z:
            if x>cutoff:
                return None
            z = x
    return z-extra


def enumerate_all(v,s,t,w,h):
    """Recompute each depth from scratch, without pruning."""
    d = scores(v,s,t)
    high = max(w)+len(w)
    options = ((len(s)+len(t)-d[p], direct(w,k,high), p) for k,p in enumerate(v))
    best = min((a for a in options if a[1]<=h), default=None)
    return (best[2],best[0],best[1]) if best is not None else None


def length_first(v,s,t,w,h,prune):
    """Sort by length. Stop after the shortest feasible length class."""
    n = len(w)
    if prune and 2*h<n:
        return None
    d = scores(v,s,t)
    indices = range(n+1)
    if prune and h<n-1:
        # A non-base pivot k has unweighted hub depth max(k,n-k).
        indices = range(n-h,h+1)
    ordered = sorted((len(s)+len(t)-d[v[k]],k) for k in indices)
    best = None
    for length,k in ordered:
        if best is not None and length>best[1]:
            break
        # Pivots with equal length are visited in increasing label order.
        cost = direct(w,k,h if best is None else best[2]-1)
        if cost is not None:
            best = (v[k],length,cost)
    return best


def sorted_pruned(v,s,t,w,h):
    return length_first(v,s,t,w,h,True)


def sorted_raw(v,s,t,w,h):
    return length_first(v,s,t,w,h,False)


def scan_pruned(v,s,t,w,h):
    if 2*h<len(w):
        return None
    return choose_pivot(v,s,t,w,h)


METHODS = dict(zip(NAMES,(scan_pruned,sorted_pruned,enumerate_all,
                         choose_pivot,sorted_raw,band_pivot)))


def batch(fn, args, loops):
    start = perf_counter_ns()
    for _ in range(loops):
        ans = fn(*args)
    return perf_counter_ns()-start, ans


def measure():
    order = Random(3901)
    for key,args in cases():
        warm, times = {}, {}
        for name,fn in METHODS.items():
            times[name],warm[name] = batch(fn,args,1)
        assert len(set(warm.values()))==1, (key,warm)
        answer = warm['scan']
        pivot,length,peak = answer if answer is not None else (-1,-1,-1)
        loops = {name:max(1,min(16384,ceil(400_000/max(dt,1))))
                 for name,dt in times.items()}
        for trial in range(REPEATS):
            names = list(METHODS)
            order.shuffle(names)
            for rank,name in enumerate(names):
                elapsed,observed = batch(METHODS[name],args,loops[name])
                assert observed==answer
                yield (*key,args[-1],pivot,length,peak,trial,rank,
                       name,loops[name],elapsed)


HEADER = ['n','family','seed','cap_rule','cap','pivot','flips','hub_depth',
          'repeat','order','method','calls','elapsed_ns']


def save(path, header, rows):
    with path.open('w', newline='') as f:
        writer = csv.writer(f,lineterminator='\n')
        writer.writerow(header)
        writer.writerows(rows)


def summary():
    groups = {}
    with (HERE/'bench-raw.csv').open(newline='') as data:
        for r in csv.DictReader(data):
            key = int(r['n']),r['family'],int(r['seed']),r['cap_rule']
            i = int(r['repeat'])
            item = (int(r['cap']),int(r['pivot']),int(r['flips']),int(r['hub_depth']))
            expected,bytrial = groups.setdefault(key,(item,{}))
            assert expected==item and 0<=i<REPEATS
            bymethod = bytrial.setdefault(i,{})
            assert r['method'] not in bymethod
            bymethod[r['method']] = int(r['elapsed_ns'])/int(r['calls'])
    combos = {}
    for key,args in cases():
        n,family,seed,rule = key
        actual,bytrial = groups.pop(key)
        ans = choose_pivot(*args)
        assert actual==(args[-1],*(ans if ans is not None else (-1,-1,-1)))
        assert len(bytrial)==REPEATS and all(set(r)==set(METHODS) for r in bytrial.values())
        t = {name:median(x[name] for x in bytrial.values()) for name in NAMES}
        row = [int(ans is not None)]+[t[k]/1000 for k in NAMES]
        row.extend([t['sorted']/t['scan'], t['full']/t['scan_raw'],t['sorted_raw']/t['scan_raw'],t['sorted']/t['band']])
        combos.setdefault((n,family,rule),[]).append(row)
    assert not groups
    for key,rows in combos.items():
        assert len(rows)==len(SEEDS)
        yield (*key, sum(r[0] for r in rows),
               *[round(median(x),4) for x in list(zip(*rows))[1:]])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write',action='store_true',help='replace saved timings')
    args = parser.parse_args()
    if args.write:
        save(HERE/'bench-raw.csv',HEADER,measure())
    results = list(summary())
    names = ['n','family','cap_rule','feasible'] + [k+'_us' for k in NAMES]
    names += ['sorted_over_scan','full_over_raw_scan','raw_sorted_over_raw_scan','sorted_over_band']
    if args.write:
        save(HERE/'bench-summary.csv',names,results)
    with (HERE/'bench-summary.csv').open() as f:
        assert list(csv.reader(f))==[names]+[list(map(str,row)) for row in results]
    print(','.join(names))
    for row in results:
        if row[0]==max(SIZES):
            print(','.join(map(str,row)))


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    main()
