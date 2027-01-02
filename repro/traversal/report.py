"""Recompute the article totals directly from saved walks and alternatives."""
from pathlib import Path
import csv
import gzip
import json
from itertools import groupby

HERE = Path(__file__).resolve().parent


def read(filename):
    with (HERE / filename).open(encoding='ascii', newline='') as f:
        return list(csv.DictReader(f))


def item(row):
    return int(row['n']), row['model'], int(row['seed']), int(row['stretch'])


def count_runs(prefix):
    original = read(prefix + 'runs.csv')
    alt = read(prefix + 'alternatives.csv')
    cases = {}
    with (HERE / (prefix + 'inputs.jsonl')).open() as f:
        for line in f:
            d = json.loads(line)
            assert item(d) not in cases
            cases[item(d)] = d
    all_runs = {r['run_id']: r for r in original + alt}
    assert len(all_runs) == len(original) + len(alt)
    seen = set()
    states = walks = 0
    for fname in ('states.csv.gz', 'alternative-states.csv.gz'):
        with gzip.open(HERE / (prefix + fname), 'rt', encoding='ascii') as f:
            for rid, seq in groupby(csv.DictReader(f), lambda x: x['run_id']):
                assert rid not in seen
                seen.add(rid)
                record = all_runs[rid]
                p = cases[item(record)]
                n, b = p['n'], int(record['b'])
                edges = set(map(tuple, p['start']))
                fixed = set(map(tuple, p['fixed']))
                peak = bad = visits = 0
                for j, row in enumerate(seq):
                    assert j == int(row['step'])
                    if j:
                        a, c, l, r = (int(row[k]) for k in (
                            'removed_a', 'removed_b', 'added_a', 'added_b'))
                        assert a < l < c < r or l < a < r < c
                        edges.remove((a, c))
                        assert (l, r) not in edges
                        edges.add((l, r))
                    assert fixed <= edges and len(edges) == n-2
                    depth = bytes.fromhex(row['inside_hex'])
                    assert len(depth) == n
                    delta = [0] * (n+1)
                    for a, c in edges:
                        delta[a] += 1
                        delta[c] -= 1
                    level = 1
                    for i, value in enumerate(depth):
                        level += delta[i]
                        assert value == level
                    assert max(depth) == int(row['peak'])
                    peak = max(peak, max(depth))
                    bad += sum(d > b+1 for d in depth)
                    visits += sum(depth)
                    states += 1
                    walks += n
                assert edges == set(map(tuple, p['end']))
                assert j == int(record['flips'])
                assert peak == int(record['peak']) and bad == int(record['bad_walks'])
                assert visits == int(record['patch_visits'])
                assert n*(j+1) == int(record['walks'])
    assert seen == set(all_runs)
    by_case = {(item(r), r['method']): r for r in original + alt}
    choices = read(prefix + 'candidates.csv')
    for key, seq in groupby(choices, lambda r: (
            int(r['n']), r['model'], int(r['seed']), 1)):
        groups = [list(g) for _, g in groupby(seq, lambda r: r['stage'])]
        assert len(groups) == 1+len(cases[key]['fixed'])
        h = 1+int(by_case[key, 'protected']['b'])
        cap = max(min(int(r['peak']) for r in g if r['pivot'] != '-1') for g in groups)
        assert cap == int(by_case[key, 'peak_fan']['peak'])
        for name in ('peak_fan', 'guarded'):
            costs = []
            for g in groups:
                chosen, = [r for r in g if r[name] == '1']
                ceiling = h if name == 'guarded' else cap
                assert int(chosen['peak']) <= ceiling
                assert int(chosen['flips']) == min(int(r['flips']) for r in g
                    if int(r['peak']) <= ceiling and
                    (name == 'guarded' or r['pivot'] != '-1'))
                costs.append(int(chosen['flips']))
            assert sum(costs) == int(by_case[key, name]['flips'])
    print('New layouts' if prefix else 'Main study')
    for m in ('balanced', 'uniform', 'both'):
        keys = [key for key in cases if key[1] != 'swap' and key[3] == 1
                and (key[1] == m or m == 'both')]
        def values(method, field):
            return [int(by_case[k, method][field]) for k in keys]
        methods = ('protected', 'parent_first', 'fan', 'peak_fan', 'lawson', 'guarded')
        bad = [sum(x>1 for x in values(method, 'excess')) for method in methods]
        p, g = values('protected', 'flips'), values('guarded', 'flips')
        assert p == values('parent_first', 'flips')
        assert all(x>=y for x,y in zip(p,g)) and bad[0] == bad[-1] == 0
        print(m, len(keys), 'over cap', dict(zip(methods,bad)))
        print('shorter', sum(x>y for x,y in zip(p,g)), 'total flips', sum(p),
              'to', sum(g), 'saving %.2f%%' % (100-100*sum(g)/sum(p)))
        if m == 'both' and not prefix:
            print('Lawson 2:1 over cap', sum(int(by_case[(n,model,j,2),'lawson']['excess'])>1
                                          for n,model,j,_ in keys))
            print('one extra level', values('protected','excess').count(1))
            for method in ('protected','guarded','lawson'):
                group = [by_case[k,method] for k in keys]
                print('minimum quality declined', method,
                      sum(float(r['quality_min']) < float(r['quality_end']) for r in group))
    return len(seen), states, walks


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    totals = tuple(map(sum, zip(count_runs(''), count_runs('robustness-'))))
    print('All paths, states, walks', *totals)
    assert totals == (1962, 191154, 14113856)
