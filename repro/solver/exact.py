"""Exact capped rotation distance for ordered full binary trees.

Python 3.10+, standard library. Use nested tuples with integer leaves as in
route.py. Sparse residual blocks can be exponentially expensive; this method
is designed for small vacancy 2**h - n. No heuristic or depth cutoff is used.
"""
from collections import deque
from dataclasses import dataclass
import route as R
import preorder as P


@dataclass
class Result:
    distance: int | None
    path: list | None
    frozen_splits: int
    blocks: tuple  # (number of leaves, local cap) for each residual search

    @property
    def residual_leaves(self):
        return sum(n for n, _ in self.blocks)


def _row(start, cap, target=None):
    """Unweighted BFS over preorder strings. Without a target, visit the component."""
    row = {start: (0, None)}
    todo = deque([start])
    while todo:
        u = todo.popleft()
        d = row[u][0]
        for v in P.turns(u):
            if v in row or not P.fits(v, cap):
                continue
            row[v] = (d + 1, u)
            if v == target:
                return row
            todo.append(v)
    return row


def solve(s, t, h=None, *, path=False, cache=None):
    """Return exact distance, optional shortest route, and a search profile.

    The default cap is the minimum possible peak height. Unequal leaf words,
    illegal endpoints and disconnected pairs have distance None. If provided,
    cache must be a dictionary reserved for this solver. It stores complete
    BFS rows for repeated queries; the default search stops upon reaching t.
    """
    labels, hs = R.shape_data(s)
    target, ht = R.shape_data(t)
    if labels != target:
        return Result(None, None, 0, ())
    if h is None:
        h = R.minimum_peak(s, t)
    if max(hs, ht) > h:
        return Result(None, None, 0, ())
    blocks = []
    frozen = 0

    # Matched splits put corresponding subtrees at the same preorder offsets.
    # Prefix mismatch counts make each equality test constant time, including
    # for independently allocated combs. No deep tuple is hashed or compared.
    src, dst = P.pack(s), P.pack(t)
    end_s, end_t = P.ends(src), P.ends(dst)
    mismatches = [0]
    for x, y in zip(src, dst):
        mismatches.append(mismatches[-1] + (x != y))

    def visit(a, b, cap, lo):
        nonlocal frozen
        hi = end_s[lo]
        assert hi == end_t[lo]
        if mismatches[hi] == mismatches[lo]:
            return 0, [a] if path else None
        n = (hi - lo + 1) // 2
        # Only frozen splits recurse. Here cap <= n.bit_length(), irrespective
        # of the height of the original tree. Equality still allows a turn.
        if cap <= n.bit_length() and 4*n > 3*(1 << cap):
            frozen += 1
            mid = end_s[lo + 1]
            if mid != end_t[lo + 1]:
                return None, None
            dl, left = visit(a[0], b[0], cap - 1, lo + 1)
            if dl is None:
                return None, None
            dr, right = visit(a[1], b[1], cap - 1, mid)
            if dr is None:
                return None, None
            return dl + dr, R.pair(left, right) if path else None

        blocks.append((n, cap))
        start, goal = src[lo:hi], dst[lo:hi]
        if cache is None:
            row = _row(start, cap, goal)
        else:
            key = (start, cap)
            if key not in cache:
                cache[key] = _row(start, cap)
            row = cache[key]
        if goal not in row:
            return None, None
        if not path:
            return row[goal][0], None
        word, _ = R.shape_data(a)
        states = [b]
        u = row[goal][1]
        while u != start:
            states.append(P.unpack(u, word))
            u = row[u][1]
        states.append(a)
        return row[goal][0], states[::-1]

    d, states = visit(s, t, h, 0)
    result = Result(d, states, frozen, tuple(blocks))
    n = len(labels)
    assert result.residual_leaves <= n
    if h <= n.bit_length():
        assert result.residual_leaves <= 3*((1 << h) - n)
    return result


def distance(s, t, h=None):
    return solve(s, t, h).distance


def shortest_path(s, t, h=None):
    return solve(s, t, h, path=True).path


def near_full(h=10, start=0):
    """Embed the six-state, five-leaf path in a full frame of cap h."""
    if h < 3:
        raise ValueError('need h >= 3')
    a, b, c, d, e = range(start, start + 5)
    s, t = (a, ((b, c), (d, e))), (((a, b), (c, d)), e)
    for level in range(3, h):
        other = R.balanced(1 << level, start + R.size(s))
        s, t = (s, other), (t, other)
    return s, t


if __name__ == '__main__':
    import argparse
    cli = argparse.ArgumentParser(description='Exact height-constrained rotation distance')
    cli.add_argument('source', nargs='?')
    cli.add_argument('target', nargs='?')
    cli.add_argument('--cap', type=int)
    cli.add_argument('--path', action='store_true', help='include rotation indices')
    args = cli.parse_args()
    if args.source is None and args.target is None:
        a, b = near_full()
    elif args.source is None or args.target is None:
        cli.error('give both trees or omit both to run the 1021-leaf example')
    else:
        a, x = R.parse(args.source)
        b, y = R.parse(args.target)
        if x != y:
            cli.error('different leaf words')
    h = R.minimum_peak(a, b) if args.cap is None else args.cap
    answer = solve(a, b, h, path=args.path)
    print('leaves', len(R.shape_data(a)[0]), 'cap', h, 'distance', answer.distance,
          'fixed splits', answer.frozen_splits, 'residual blocks', answer.blocks)
    if answer.path is not None:
        ids = R.encode(answer.path)
        if not R.replay(a, b, h, ids):
            raise RuntimeError('replay failed')
        print('codes', ids)
