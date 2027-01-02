"""Shortest routes through a depth-feasible fan of a convex cell.

Vertices must be listed in increasing boundary order, from one end of the
base to the other. Local diagonal sets contain pairs of these vertex labels.
Only the order and the supplied weights matter. The caller supplies valid
triangulations and endpoints with one level to spare.
"""


def fan_costs(vertices, weights):
    """Weighted entry depths of all fans in vertex order."""
    w = list(weights)
    n = len(w)
    assert n >= 2 and len(vertices) == n+1
    assert all(v >= 0 for v in w)
    suffix = [0]*(n+2)
    for j in range(n-1, -1, -1):
        suffix[j] = max(suffix[j+1], w[j]+n+1-j)
    heights = []
    prefix = 0
    for k in range(n+1):
        depth = max(prefix, suffix[k+1])
        if k:
            depth = max(depth, w[k-1]+k)
            prefix = max(prefix, w[k-1]+k+1)
        if k < n:
            depth = max(depth, w[k]+n-k)
        heights.append(depth-int(k == 0 or k == n))
    return heights


def choose_pivot(vertices, src, dst, weights, cap):
    """Return (label, flips, hub depth) or None if all fans exceed cap.

    For endpoints at weighted depth <= cap-1, a feasible fan suffices.
    Among feasible pivots minimize flip count, then fan depth, then label.
    The optimum is over paths required to pass through some complete fan.
    """
    costs = fan_costs(vertices, weights)
    degree = dict.fromkeys(vertices, 0)
    for arcs in (src, dst):
        for a, b in arcs:
            degree[a] += 1
            degree[b] += 1
    best = min(((len(src)+len(dst)-degree[v], h, v)
                for v, h in zip(vertices, costs) if h <= cap), default=None)
    if best is None:
        return None
    length, h, v = best
    return v, length, h


def fan_path(vertices, src, pivot):
    """List the degree-increasing flips in a depth-controlled order.

    Cut the boundary order immediately after the pivot and omit the pivot.
    Every remaining diagonal covers an interval of this chain. The intervals
    form a binary forest, with chain sides as leaves. The first pass parses
    the forest by counting how many intervals start at each chain vertex.
    """
    v = list(vertices)
    k = v.index(pivot)
    n = len(v)-1
    chain = v[k+1:] + v[:k]
    index = {a: i for i, a in enumerate(chain)}
    opened = [0]*n
    for a, b in src:
        if a != pivot and b != pivot:
            opened[min(index[a], index[b])] += 1

    # Each internal node stores (left label, right label, split, left, right).
    # The left child is the shorter interval at the same start.
    roots = []
    for i in range(n-2, -1, -1):
        tree = (chain[i], chain[i+1], None, None, None)
        for _ in range(opened[i]):
            other = roots.pop()
            assert tree[1] == other[0]
            tree = (tree[0], other[1], tree[1], tree, other)
        roots.append(tree)

    # First expose the base. Then consume each side from the pivot out.
    # The two stack traversals simply collect nodes in opposite preorders.
    central, right, left = [], [], []
    stack = roots.copy()
    while stack:
        a, b, c, l, r = stack.pop()
        if c is None or (a < pivot and b < pivot):
            continue
        if b < pivot:
            assert a > pivot
            central.append(((b,a), (min(pivot,c),max(pivot,c))))
        else:
            right.append(((a,b), (pivot,c)))
        stack.extend((r, l))
    stack = roots[::-1]
    while stack:
        a, b, c, l, r = stack.pop()
        if c is None or (a > pivot and b > pivot):
            continue
        if a < pivot:
            left.append(((a,b), (c,pivot)))
        stack.extend((l, r))
    return central + right + left


def through_fan(vertices, src, dst, pivot):
    """Shortest route constrained to visit the fan at pivot."""
    forward = fan_path(vertices, src, pivot)
    backward = fan_path(vertices, dst, pivot)
    return forward + [(new, old) for old, new in reversed(backward)]
