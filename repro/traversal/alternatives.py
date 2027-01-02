"""Depth-aware fan baseline and checked stage substitutions, one embedding."""
from concurrent.futures import ProcessPoolExecutor
from pathlib import Path
from itertools import combinations
import argparse, csv, gzip, io
import experiment as ex
import robustness

HERE = Path(__file__).resolve().parent


def evaluate(args):
    n, model, seed, stretch = args
    if seed >= 20:
        assert n == 64
        fixed = robustness.sample(seed)
        s, t = robustness.endpoints(model, seed, fixed)
    else:
        s, t, fixed = ex.instance(n, model, seed)
    start, end = ex.pp.diagonals(s), ex.pp.diagonals(t)
    coords = ex.coordinates(n, seed, stretch)
    stages = ex.schedule(n, fixed, start, end)
    protected = list(ex.pp.flips(ex.pp.protected(s, t, fixed)))
    b = max(ex.pp.cost(s), ex.pp.cost(t))
    current = set(start)
    cand, by_stage = [], []
    for index, (verts, src, dst) in enumerate(stages):
        active = set(combinations(verts, 2)) - ex.boundary(verts)
        assert current & active == src
        original = [p for p in protected if p[0] in active]
        target = (current - src) | dst

        def score(pivot, moves):
            check = current.copy()
            peak = max(ex.levels(check, n))
            for move in moves:
                assert move[0] in active and move[1] in active
                ex.apply(check, move)
                peak = max(peak, max(ex.levels(check, n)))
            assert check == target
            return peak, len(moves), pivot, moves

        old = score(-1, original)
        assert old[0] <= b+1
        fans = [score(u, ex.via(verts, src, dst, coords, u)) for u in verts] if src != dst else [score(-2, [])]
        by_stage.append((old, fans))
        current = target
    assert current == end and protected == [m for old, _ in by_stage for m in old[-1]]
    cap = max(min(a[0] for a in fans) for _, fans in by_stage)
    paths = {'peak_fan': [], 'guarded': []}
    for index, (old, fans) in enumerate(by_stage):
        def best(options, ceiling):
            return min((a for a in options if a[0] <= ceiling),
                       key=lambda a: (a[1], a[2] >= 0, a[0], a[2]))
        alt = best(fans, cap)
        selected = best([old] + fans, b+1)
        paths['peak_fan'].extend(alt[-1])
        paths['guarded'].extend(selected[-1])
        for peak, count, pivot, _ in [old] + fans:
            cand.append(dict(n=n, model=model, seed=seed, stage=index, b=b,
                             pivot=pivot, peak=peak, flips=count,
                             peak_fan=int(pivot == alt[2]), guarded=int(pivot == selected[2])))
    out = io.StringIO()
    w = csv.writer(out, lineterminator='\n')
    rows = []
    for name, seq in paths.items():
        rid = f'{n}-{model}-{seed}-{stretch}-{name}'
        row = dict(run_id=rid, n=n, model=model, seed=seed, stretch=stretch, method=name,
                   b=b, missing=len(end-start))
        row.update(ex.replay(coords, n, fixed, start, end, b, seq, rid, w))
        if name == 'guarded':
            assert row['peak'] <= b+1 and len(seq) <= len(protected)
        else:
            assert row['peak'] == cap
        rows.append(row)
    return cand, rows, out.getvalue().encode('ascii')


def main():
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='replace saved tables')
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--layouts', action='store_true', help='evaluate 20 new dissection layouts')
    args = parser.parse_args()
    def check(filename, data):
        path = HERE / (('robustness-' if args.layouts else '') + filename)
        if filename.endswith('.gz'):
            if args.write:
                with gzip.GzipFile(path, mode='wb', mtime=0, compresslevel=6) as f:
                    f.write(data)
            with gzip.open(path, 'rb') as f:
                assert f.read() == data
        else:
            if args.write:
                path.write_bytes(data)
            assert path.read_bytes() == data
    candidates, rows = [], []
    traces = [b'run_id,step,removed_a,removed_b,added_a,added_b,peak,inside_hex\n']
    params = [x for x in ex.plan() if x[3] == 1]
    if args.layouts:
        params = [(64, model, j, 1) for model in ('balanced', 'uniform') for j in range(20, 40)]
    with ProcessPoolExecutor(args.workers) as pool:
        for opts, results, states in pool.map(evaluate, params):
            candidates.extend(opts)
            rows.extend(results)
            traces.append(states)
    check('candidates.csv', ex.table(candidates))
    check('alternatives.csv', ex.table(rows))
    check('alternative-states.csv.gz', b''.join(traces))
    check('alternative-summary.csv', ex.table(ex.summary(rows)))
    print(len(rows), 'replays,', sum(1+r['flips'] for r in rows), 'states,',
          sum(r['walks'] for r in rows), 'walks')
    print(len(candidates), 'stage candidates, including original paths')

if __name__ == '__main__':
    main()
