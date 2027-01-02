"""Every endpoint pair and common subset through seven leaves."""
from whole import pp, transform


def check(s, t, fixed, w):
    n = len(w)
    path = transform(s, t, fixed, w)
    assert path[0] == s and path[-1] == t
    assert all(fixed <= pp.diagonals(x) for x in path)
    assert sum(1 for _ in pp.flips(path)) == len(path)-1
    H = max(pp.cost(x, w) for x in (s,t))
    assert max(pp.cost(x, w) for x in path) <= H+1
    assert len(path)-1 <= min(pp.cell_square_budget(n, fixed),
                              6*(2*(n-1)+sum(w)-H-(n-1)*min(w)))
    return path


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Keep assertions enabled')
    count = 0
    for n in range(2,8):
        trees = pp.shapes(0, n)
        for i, s in enumerate(trees):
            for t in trees[i:]:
                common = sorted(pp.diagonals(s) & pp.diagonals(t))
                caps = [max(x,y) for x,y in zip(pp.exit_depths(s),pp.exit_depths(t))]
                w = [max(caps)-x for x in caps]
                for mask in range(1 << len(common)):
                    fixed = {e for j,e in enumerate(common) if (mask>>j)&1}
                    path = check(s, t, fixed, w)
                    for state in path:
                        assert all(x<=y+1 for x,y in zip(pp.exit_depths(state),caps))
                    custom = [(i+3*j+mask)%7 for j in range(n)]
                    other = check(s, t, fixed, custom)
                    assert other == transform(s,t,fixed,[x+10**6 for x in custom])
                    count += 1
    print(count, 'endpoint pairs with chosen subsets, two weight rules and a translated copy')
    assert count == 36804
