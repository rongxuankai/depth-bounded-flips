"""Holdout checks with five random noncrossing interfaces at n = 64."""
import argparse
from concurrent.futures import ProcessPoolExecutor
import csv
import gzip
import io
import json
from random import Random
import experiment as ex


def sample(seed):
    rng = Random(200000 + seed)
    reference = ex.draw(list(range(64)), 'uniform', rng)
    return set(rng.sample(sorted(ex.pp.diagonals(reference)), 5))


def endpoints(model, seed, fixed):
    rng = Random(seed)

    def tree(a, b):
        if b == a + 1:
            return a
        parts = []
        i = a
        while i < b:
            j = max((v for u, v in fixed if u == i and v <= b and (u, v) != (a, b)),
                    default=i + 1)
            parts.append(tree(i, j))
            i = j
        return ex.draw(parts, model, rng)
    return tree(0, 64), tree(0, 64)


def trial(args):
    model, seed = args
    n = 64
    fixed = sample(seed)
    s, t = endpoints(model, seed, fixed)
    p = ex.coordinates(n, seed, 1)
    src, dst = ex.pp.diagonals(s), ex.pp.diagonals(t)
    assert fixed <= src & dst and len(fixed) == 5
    tasks = ex.schedule(n, fixed, src, dst)
    b = max(ex.pp.cost(s), ex.pp.cost(t))
    moves = list(ex.pp.flips(ex.pp.protected(s, t, fixed)))
    paths = dict(protected=moves, parent_first=ex.root_first(tasks, moves))
    for method in ('fan', 'lawson'):
        paths[method] = ex.baseline(n, tasks, src, dst, p, method)
    raw = dict(n=n, model=model, seed=seed, stretch=1, coordinates=p,
               fixed=sorted(fixed), start=sorted(src), end=sorted(dst))
    output = io.StringIO()
    writer = csv.writer(output, lineterminator='\n')
    rows = []
    for method, seq in paths.items():
        rid = f'{n}-{model}-{seed}-1-{method}'
        row = dict(run_id=rid, n=n, model=model, seed=seed, stretch=1, method=method,
                   b=b, missing=len(dst-src))
        row.update(ex.replay(p, n, fixed, src, dst, b, seq, rid, writer))
        if method == 'protected':
            assert row['peak'] <= b + 1
        rows.append(row)
    return raw, rows, output.getvalue()


def main():
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--workers', type=int, default=1)
    parser.add_argument('--write', action='store_true')
    args = parser.parse_args()
    cases = [(m, seed) for m in ('balanced', 'uniform') for seed in range(20, 40)]
    inputs, runs = [], []
    traces = ['run_id,step,removed_a,removed_b,added_a,added_b,peak,inside_hex\n']
    with ProcessPoolExecutor(args.workers) as pool:
        for raw, rows, states in pool.map(trial, cases):
            inputs.append(json.dumps(raw, separators=(',', ':')) + '\n')
            runs.extend(rows)
            traces.append(states)
    assert len({frozenset(sample(s)) for _, s in cases}) == 20
    for filename, data in [('inputs.jsonl', ''.join(inputs).encode()),
                           ('runs.csv', ex.table(runs)),
                           ('summary.csv', ex.table(ex.summary(runs))),
                           ('states.csv.gz', ''.join(traces).encode())]:
        path = ex.HERE / ('robustness-' + filename)
        if filename.endswith('.gz'):
            if args.write:
                with gzip.GzipFile(path, 'wb', mtime=0, compresslevel=6) as f:
                    f.write(data)
            with gzip.open(path, 'rb') as f:
                assert f.read() == data
        else:
            if args.write:
                path.write_bytes(data)
            assert path.read_bytes() == data
    print(len(runs), 'paths,', sum(r['flips']+1 for r in runs), 'states,',
          sum(r['walks'] for r in runs), 'walks')


if __name__ == '__main__':
    main()
