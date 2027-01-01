"""Compare two explicit, legal paths. These finite counts do not lower-bound distance."""
from functools import reduce
from protected_paths import cost, flips, leaves, pop_first, weighted

def left_comb(xs):
    return reduce(lambda left, right: (left, right), xs)

def compare(k):
    w = {j: max(j - 2, 0) for j in range(k + 1)}
    s = (0, left_comb(range(1, k + 1)))
    t = left_comb(range(k + 1))
    assert cost(s, w) == cost(t, w) == k
    first = weighted(s, t, w)
    direct = pop_first(t)[::-1]
    for path in (first, direct):
        assert path[0] == s and path[-1] == t
        assert all(leaves(v) == tuple(range(k + 1)) for v in path)
        assert max(cost(v, w) for v in path) <= k + 1
        assert sum(1 for _ in flips(path)) == len(path) - 1
    print(k + 1, k, len(first) - 1, len(direct) - 1,
          max(cost(v, w) for v in first), max(cost(v, w) for v in direct))

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run with assertions enabled')
    print('leaves endpoint_height packing_turns direct_turns packing_peak direct_peak')
    for k in (12, 24, 48):
        compare(k)
