"""Replay the minimal incompatible sets construction and check small cases by BFS."""
from collections import deque


def endpoints(k):
    a, b, c, d, e, f = range(k, k + 6)
    s = ((a, (b, c)), ((d, e), f))
    t = (((a, b), (c, d)), (e, f))
    for i in reversed(range(k)):
        s, t = (i, s), (i, t)
    return s, t


def describe(t):
    """Return left endpoint, right endpoint, height and internal intervals."""
    if isinstance(t, int):
        return t, t + 1, 0, set()
    i, j, a, left = describe(t[0])
    m, r, b, right = describe(t[1])
    assert j == m
    return i, r, 1 + max(a, b), left | right | {(i, r)}


def rotations(t):
    if isinstance(t, int):
        return
    x, y = t
    if isinstance(x, tuple):
        yield x[0], (x[1], y)
    if isinstance(y, tuple):
        yield (x, y[0]), y[1]
    for u in rotations(x):
        yield u, y
    for v in rotations(y):
        yield x, v


def allowed(t, h, keep):
    for u in rotations(t):
        _, _, height, intervals = describe(u)
        if height <= h and keep <= intervals:
            yield u, intervals


def distance(s, t, h, keep):
    queue = deque([(s, 0)])
    seen = {s}
    while queue:
        x, d = queue.popleft()
        if x == t:
            return d
        for y, _ in allowed(x, h, keep):
            if y not in seen:
                seen.add(y)
                queue.append((y, d + 1))
    return None


def deletions(k, r):
    if r == k:
        offset = k - 1
        labels = (17, 24, 14, 4, 46, 47, 3, 37)
    else:
        yield r, k + 6
        offset = k
        labels = (13, 35, 36, 3)
    for ij in labels:
        i, j = divmod(ij, 10)
        yield offset + i, offset + j
    if r != k:
        yield r - 1, r + 1


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for k in range(1, 13):
        s, t = endpoints(k)
        n, h = k + 6, k + 3
        common = {(i, n) for i in range(1, k + 1)}
        a, b = describe(s), describe(t)
        assert a[:3] == b[:3] == (0, n, h)
        assert (a[3] & b[3]) - {(0, n)} == common
        assert distance(s, t, h, common) is None
        for r in range(1, k + 1):
            keep = common - {(r, n)}
            steps = list(deletions(k, r))
            assert len(steps) == (8 if r == k else 6)
            x = s
            for edge in steps:
                assert edge in describe(x)[3]
                x, = [y for y, arcs in allowed(x, h, keep) if edge not in arcs]
            assert x == t and distance(s, t, h, keep) == len(steps)
    print("PASS: 12 blocked sets and all 78 single releases, with shortest lengths.")


if __name__ == "__main__":
    main()
