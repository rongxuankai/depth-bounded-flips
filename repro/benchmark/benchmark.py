"""Run single-query exact distance searches near the depth limit."""
import argparse
from collections import deque
import csv
import gc
from pathlib import Path
import statistics
import sys
import time
import tracemalloc

HERE = Path(__file__).resolve().parent
CAP = 10
DEFICITS = (3, 7, 11, 13, 15)
TRIALS = 7
FIELDS = ('cap', 'deficit', 'leaves', 'local_cap', 'local_leaves', 'states',
          'distance', 'median_ms', 'peak_bytes', 'target_preorder')
COLUMNS = FIELDS + tuple(f'trial_{i+1}_ms' for i in range(TRIALS))


def packed_left(size, height, offset=0):
    """First legal shape in preorder with leaf 0 ordered before branch 1."""
    if size == 1:
        return offset
    left = max(1, size - (1 << (height - 1)))
    return (packed_left(left, height - 1, offset),
            packed_left(size - left, height - 1, offset + left))


def choose_target(source, cap, route):
    """Independent nested-pair BFS. Take the final newly discovered vertex."""
    todo = deque([source])
    seen = {source: 0}
    while todo:
        u = todo.popleft()
        for v in route.rotations(u):
            if v not in seen and route.height(v) <= cap:
                seen[v] = seen[u] + 1
                todo.append(v)
    target = next(reversed(seen))
    return target, seen[target], len(seen)


def trial(delta, exact, route, preorder):
    j = delta.bit_length() + 1
    s = (1 << j) - delta
    a = packed_left(s, j)
    b, distance, count = choose_target(a, j, route)
    target = preorder.pack(b)
    # Check the number of distinct states stored by early-stopping byte BFS.
    row = exact._row(preorder.pack(a), j, target)
    assert len(row) == count and row[target][0] == distance
    del row
    for level in range(j, CAP):
        sibling = route.balanced(1 << level, route.size(a))
        a, b = (a, sibling), (b, sibling)
    n = (1 << CAP) - delta
    assert route.size(a) == route.size(b) == n
    path = exact.solve(a, b, CAP, path=True).path
    assert len(path) == distance + 1
    assert route.replay(a, b, CAP, route.encode(path))
    del path

    def verify(result):
        assert result.distance == distance
        assert result.frozen_splits == CAP - j
        assert result.blocks == ((s, j),)

    verify(exact.solve(a, b, CAP))
    samples = []
    for _ in range(TRIALS):
        gc.collect()
        start = time.perf_counter_ns()
        result = exact.solve(a, b, CAP)
        elapsed = time.perf_counter_ns() - start
        verify(result)
        samples.append(elapsed / 1e6)
        del result
    gc.collect()
    tracemalloc.start(1)
    result = exact.solve(a, b, CAP)
    peak = tracemalloc.get_traced_memory()[1]
    tracemalloc.stop()
    verify(result)
    return (CAP, delta, n, j, s, count, distance,
            f'{statistics.median(samples):.6f}', peak, target.hex(),
            *(f'{t:.6f}' for t in samples))


def main():
    if not __debug__ or tracemalloc.is_tracing():
        raise RuntimeError('Enable assertions and leave tracing off at startup.')
    parser = argparse.ArgumentParser(description=__doc__)
    candidates = [HERE, HERE.parent / 'solver', HERE.parent / 'repro' / 'solver']
    default = next((p for p in candidates if (p / 'exact.py').exists()), None)
    parser.add_argument('--solver', type=Path, default=default,
                        help='directory containing exact.py, route.py and preorder.py')
    args = parser.parse_args()
    if args.solver is None or not (args.solver / 'exact.py').is_file():
        parser.error('Specify --solver with the directory containing exact.py.')
    sys.path.insert(0, str(args.solver.resolve()))
    import exact
    import route
    import preorder

    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(COLUMNS)
    for delta in DEFICITS:
        writer.writerow(trial(delta, exact, route, preorder))
        sys.stdout.flush()


if __name__ == '__main__':
    main()
