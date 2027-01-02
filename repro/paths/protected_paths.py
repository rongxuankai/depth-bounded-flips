"""Witnesses for linear protected flip paths. Python 3.10+, standard library.

A tree is a nested pair with leaves numbered 0,...,n-1 in order. A node
spanning leaves i,...,j-1 represents [i,j]. The base of the polygon is [0,n].
protected(s,t,C) fixes C. individual_caps(s,t,limits) bounds each exit
separately with one extra level. flips(path) lists removed/added
diagonals. The implementation materializes all states for inspection. Only
the number of flips is claimed to be linear.
"""
from functools import cache
from random import Random


def leaves(t):
    return (t,) if type(t) is int else leaves(t[0]) + leaves(t[1])


def cost(t, w=None):
    if type(t) is int:
        return 0 if w is None else w[t]
    return 1 + max(cost(t[0], w), cost(t[1], w))


def plug(t, parts):
    if type(t) is int:
        return parts[t]
    return plug(t[0], parts), plug(t[1], parts)


def pop_first(t):
    """Expose the first leaf of a nontrivial tree."""
    a, b = t
    if type(a) is int:
        return [t]
    path = [(u, b) for u in pop_first(a)]
    x, tail = path[-1][0]
    return path + [(x, (tail, b))]


def insert_last(t, y):
    """Rotate (t,y) until y is paired with the last leaf of t."""
    if type(t) is int:
        return [(t, y)]
    a, b = t
    return [(t, y)] + [(a, v) for v in insert_last(b, y)]


def pack(t, w):
    """Return the contracted tree, its substitution map and the actual path."""
    if type(t) is int:
        return t, {t: t}, [t]
    a, b = t
    p, parts, steps = pack(a, w)
    path = [(u, b) for u in steps]
    left = steps[-1]
    x, y = leaves(p)[-1], leaves(b)[0]
    if parts[x] == x and w[x] == w[y] == 0:
        parts[x] = (x, y)
        close = insert_last(left, y)
        if type(b) is int:
            return p, parts, path + close[1:]
        pop = pop_first(b)
        path.extend((left, v) for v in pop[1:])
        b = pop[-1][1]
        path.extend((u, b) for u in close)
        left = close[-1]
    q, right, steps = pack(b, w)
    path.extend((left, v) for v in steps[1:])
    return (p, q), parts | right, path


def pop_last(t):
    """Expose the rightmost leaf of a nontrivial tree."""
    a, b = t
    if type(b) is int:
        return [t]
    path = [(a, v) for v in pop_last(b)]
    rest, x = path[-1][1]
    return path + [((a, rest), x)]


def slide(s, t):
    """Move the root split one leaf at a time, as in the quadratic lemma."""
    if s == t:
        return [s]
    steps = len(leaves(t[0])) - len(leaves(s[0]))
    if steps < 0:
        return slide(t, s)[::-1]
    # Starting from the target, record how to add intervening leaves on the left.
    a, b = t[0], s[1]
    pushes = []
    for _ in range(steps):
        pop = pop_last(a)
        pushes.append(pop[::-1])
        a = pop[-1][0]
    path = [(u, b) for u in slide(s[0], a)]
    for push in reversed(pushes):
        pop = pop_first(b)
        path.extend((a, v) for v in pop[1:])
        x, b = pop[-1]
        assert push[0] == (a, x)
        # The first appended state performs the root rotation.
        path.extend((u, b) for u in push)
        a = push[-1]
    path.extend((a, v) for v in slide(b, t[1])[1:])
    assert len(path) - 1 <= (len(leaves(s)) - 2) ** 2
    return path


def fuel(w):
    return len(w) - 1 + sum(w.values()) - max(w.values())


def weighted(s, t, w):
    """Construct one path under a weighted cap with one spare level."""
    assert leaves(s) == leaves(t) == tuple(sorted(w))
    assert all(type(v) is int and v >= 0 for v in w.values())
    if s == t:
        return [s]
    h = max(cost(s, w), cost(t, w))
    if len(w) <= 4:
        path = slide(s, t)
        assert len(path) - 1 <= (len(w) - 2) ** 2 <= 6 * fuel(w)
        assert max(cost(u, w) for u in path) <= h + 1
        return path
    p, f, left = pack(s, w)
    q, g, right = pack(t, w)
    assert f == g
    assert max(len(left), len(right)) - 1 <= 2 * (len(w) - 2)
    assert left[-1] == plug(p, f) and right[-1] == plug(q, f)
    # Several consecutive identity passes can be skipped in one step.
    d = 1 if len(f) < len(w) else min(v for v in w.values() if v)
    z = {x: max(0, w[x] - d) for x in f}
    assert max(cost(p, z), cost(q, z)) + d <= h
    assert len(left) + len(right) - 2 + 6 * fuel(z) <= 6 * fuel(w)
    mid = weighted(p, q, z)
    path = left[:-1] + [plug(u, f) for u in mid] + right[-2::-1]
    assert len(path) - 1 <= 6 * fuel(w)
    assert max(cost(u, w) for u in path) <= h + 1
    return path


def cell(t, fixed):
    """Cut off only the maximal proper protected subtrees."""
    parts = {}

    def visit(u):
        word = leaves(u)
        if type(u) is int or (u is not t and (word[0], word[-1] + 1) in fixed):
            parts[word[0]] = u
            return word[0]
        return visit(u[0]), visit(u[1])

    return visit(t), parts


def transform(s, t, fixed):
    if s == t:
        return [s]
    a, parts = cell(s, fixed)
    b, goal = cell(t, fixed)
    assert parts.keys() == goal.keys()
    path = [s]

    def change(base, x):
        for u in transform(parts[x], goal[x], fixed)[1:]:
            parts[x] = u
            path.append(plug(base, parts))

    for x in parts:
        if cost(parts[x]) > cost(goal[x]):
            change(a, x)
    weights = {x: cost(u) for x, u in parts.items()}
    square = (len(weights) - 2) ** 2
    linear = 6 * fuel(weights)
    middle = slide(a, b) if square <= linear else weighted(a, b, weights)
    assert len(middle) - 1 <= min(square, linear)
    path.extend(plug(u, parts) for u in middle[1:])
    for x in parts:
        if parts[x] != goal[x]:
            change(b, x)
    n = len(leaves(s))
    assert len(path) - 1 <= 6 * (2 * (n - 1) - max(cost(s), cost(t)))
    return path


def diagonals(t):
    """Collect proper internal intervals, independently of the construction."""
    arcs = set()

    def scan(u):
        if type(u) is int:
            return u, u + 1
        i, k = scan(u[0])
        l, j = scan(u[1])
        assert k == l
        arcs.add((i, j))
        return i, j

    arcs.discard(scan(t))
    return arcs


def flips(path):
    old = diagonals(path[0])
    for t in path[1:]:
        new = diagonals(t)
        out, = old - new
        inc, = new - old
        i, j = out
        a, b = inc
        assert i < a < j < b or a < i < b < j
        yield out, inc
        old = new


def exit_depths(t):
    """Depth of each exit from its separating diagonals, without cost()."""
    n = len(leaves(t))
    # [i,j] separates the base from exits i,...,j-1.
    delta = [0] * (n + 1)
    for i, j in diagonals(t):
        delta[i] += 1
        delta[j] -= 1
    d = int(n > 1)
    answer = []
    for i in range(n):
        d += delta[i]
        answer.append(d)
    return tuple(answer)


def cell_square_budget(n, fixed):
    """Recover cell sizes from protected intervals alone, with no tree."""
    regions = set(fixed) | {(0, n)}
    sides = {(l, r): r - l for l, r in regions}
    for i, j in fixed:
        parents = [(l, r) for l, r in regions
                   if l <= i and j <= r and (l, r) != (i, j)]
        parent = min(parents, key=lambda e: e[1] - e[0])
        # The maximal nested region contributes one side in its parent.
        sides[parent] -= j - i - 1
    assert min(sides.values()) >= 2
    assert sum(r - 2 for r in sides.values()) == n - 2 - len(fixed)
    return sum((r - 2) ** 2 for r in sides.values())


def individual_caps(s, t, limits):
    """Allow exit i to reach limits[i]+1 if both endpoints meet limits[i]."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    limits = tuple(limits)
    n = len(limits)
    if n < 2 or leaves(s) != tuple(range(n)) or leaves(t) != tuple(range(n)):
        raise ValueError("Expected one limit per leaf numbered 0 through n-1")
    if any(type(v) is not int or v < 0 for v in limits):
        raise ValueError("Limits must be nonnegative integers")
    if any(d > u for a in (s, t) for d, u in zip(exit_depths(a), limits)):
        raise ValueError("An endpoint exceeds an exit limit")
    h = max(limits)
    w = {i: h - u for i, u in enumerate(limits)}
    path = weighted(s, t, w)
    assert path[0] == s and path[-1] == t
    assert len(path) - 1 <= 6 * fuel(w) <= 6 * (n - 1) * (1 + h - min(limits))
    for a in path:
        assert leaves(a) == tuple(range(n))
        assert all(d <= u + 1 for d, u in zip(exit_depths(a), limits))
    assert sum(1 for _ in flips(path)) == len(path) - 1
    return path


def protected(s, t, fixed=()):
    """Construct and verify a path retaining any subset of common diagonals."""
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    fixed = frozenset(fixed)
    n = len(leaves(s))
    assert n >= 2 and leaves(s) == leaves(t) == tuple(range(n))
    assert fixed <= diagonals(s) & diagonals(t)
    path = transform(s, t, fixed)
    assert path[0] == s and path[-1] == t
    h = max(max(exit_depths(s)), max(exit_depths(t)))
    assert len(path) - 1 <= min(cell_square_budget(n, fixed), 6 * (2 * (n - 1) - h))
    assert len(path) - 1 <= 12 * (n - 2)
    for u in path:
        assert leaves(u) == tuple(range(n))
        assert fixed <= diagonals(u)
        assert max(exit_depths(u)) == cost(u) <= h + 1
    assert sum(1 for _ in flips(path)) == len(path) - 1
    return path


@cache
def shapes(i, j):
    if j == i + 1:
        return (i,)
    return tuple((a, b) for k in range(i + 1, j)
                 for a in shapes(i, k) for b in shapes(k, j))


def exhaustive(end=7):
    """Every unordered endpoint pair including equality, every common subset."""
    for n in range(2, end + 1):
        trees = shapes(0, n)
        count = longest = extra = 0
        for i, s in enumerate(trees):
            for t in trees[i:]:
                edges = sorted(diagonals(s) & diagonals(t))
                for mask in range(1 << len(edges)):
                    fixed = [e for j, e in enumerate(edges) if (mask >> j) & 1]
                    path = protected(s, t, fixed)
                    longest = max(longest, len(path) - 1)
                    extra += max(map(cost, path)) > max(cost(s), cost(t))
                    count += 1
        print("leaves", n, "trees", len(trees), "cases", count,
              "longest witness", longest, "using extra level", extra, flush=True)


def random_checks():
    rng = Random(12007)

    def shape(items):
        if len(items) == 1:
            return items[0]
        j = rng.randrange(1, len(items))
        return shape(items[:j]), shape(items[j:])

    # Nested and disjoint protected regions plus additional optional edges.
    def instance(i, j):
        if i + 1 == j:
            return i, i, set()
        k = rng.randint(2, min(j - i, 12))
        cuts = [i] + sorted(rng.sample(range(i + 1, j), k - 1)) + [j]
        pieces = [instance(l, r) for l, r in zip(cuts, cuts[1:])]
        shared = set().union(*(u[2] for u in pieces))
        shared.update((l, r) for l, r in zip(cuts, cuts[1:]) if r > l + 1)
        return shape([u[0] for u in pieces]), shape([u[1] for u in pieces]), shared

    for n in (12, 32, 64):
        longest = 0
        for _ in range(12):
            s, t, fixed = instance(0, n)
            common = diagonals(s) & diagonals(t)
            fixed.update(e for e in sorted(common) if rng.randrange(2))
            path = protected(s, t, fixed)
            longest = max(longest, len(path) - 1)
        print("nested instances", 12, "leaves", n, "longest witness", longest, flush=True)

    # Arbitrary weights, including widely separated scales.
    for _ in range(100):
        n = rng.randint(4, 24)
        w = {i: rng.choice((0, 0, 1, 2, 4, 17, 1000000)) for i in range(n)}
        s, t = shape(list(w)), shape(list(w))
        path = weighted(s, t, w)
        assert path[0] == s and path[-1] == t
        assert sum(1 for _ in flips(path)) == len(path) - 1
        h = max(cost(s, w), cost(t, w))
        for u in path:
            assert max(d + w[i] for i, d in enumerate(exit_depths(u))) <= h + 1
    print("weighted instances", 100, "passed")

    # One tall attachment under two nested protected edges, with a large
    # top cell. Its square budget strictly exceeds the packing budget.
    for n in (24, 40, 64):
        longest = 0
        fixed = {(0, 3), (0, 6)}
        for _ in range(4):
            x, y = ((0, 1), 2), (0, (1, 2))
            s = shape([(x, (3, (4, 5)))] + list(range(6, n)))
            t = shape([(((y, 3), 4), 5)] + list(range(6, n)))
            a, left = cell(s, fixed)
            b, right = cell(t, fixed)
            assert a != b
            w = {i: min(cost(left[i]), cost(right[i])) for i in left}
            assert (len(w) - 2) ** 2 > 6 * fuel(w) and len(w) > 4
            path = protected(s, t, fixed)
            longest = max(longest, len(path) - 1)
        print("nested packing", 4, "leaves", n, "longest witness", longest, flush=True)

    # Check tight exit bounds, varying slack, and equal bounds.
    for n in (4, 13, 24, 48):
        for i in range(15):
            s, t = shape(list(range(n))), shape(list(range(n)))
            limits = list(map(max, exit_depths(s), exit_depths(t)))
            if i % 3 == 1:
                limits = [v + rng.randrange(5) for v in limits]
            if i % 3 == 2:
                limits = [max(limits)] * n
            individual_caps(s, t, limits)
        print("individual limits", 15, "leaves", n, "passed", flush=True)



if __name__ == "__main__":
    # A decagon at cap six where all three common diagonals force an extra level.
    s = ((3, (4, 5)), ((6, 7), 8))
    t = (((3, 4), (5, 6)), (7, 8))
    for x in (2, 1, 0):
        s, t = (x, s), (x, t)
    C = {(1, 9), (2, 9), (3, 9)}
    example = protected(s, t, C)
    print("decagon, protected", sorted(C))
    print("successive depths", list(map(cost, example)))
    print("flips", list(flips(example)))
    exhaustive()
    random_checks()
