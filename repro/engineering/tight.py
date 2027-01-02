"""Exact depth requirements of shortest routes through specified fans.

All vertex lists have increasing labels with the first and last defining
the base. Weights refer to the intervening boundary sides in this order.
"""
from fan import fan_costs


def intervals(vertices, arcs):
    """Find for each non-base vertex k the subtree split at k."""
    idx = {v: i for i,v in enumerate(vertices)}
    n = len(vertices)-1
    opened = [0]*n
    delta = [0]*(n+1)
    for u,v in arcs:
        a,b = idx[u],idx[v]
        opened[a] += 1
        delta[a] += 1
        delta[b] -= 1
    opened[0] += 1
    spans = [(0,n)]*(n+1)
    ends = []
    for i in range(n-1,-1,-1):
        end = i+1
        for _ in range(opened[i]):
            k, end = end, ends.pop()
            spans[k] = i,end
        ends.append(end)
    assert ends == [n]
    d = 1
    for i in range(n):
        d += delta[i]
        delta[i] = d
    return spans, delta[:n]


def forced_costs(vertices, arcs, weights):
    """Max of original depth and depth plus one outside each split."""
    spans, depths = intervals(vertices,arcs)
    n = len(depths)
    prefix = [0]*(n+1)
    suffix = [0]*(n+1)
    for i in range(n):
        prefix[i+1] = max(prefix[i], depths[i]+weights[i])
    for i in range(n-1,-1,-1):
        suffix[i] = max(suffix[i+1], depths[i]+weights[i])
    return [max(prefix[n], prefix[a]+1, suffix[b]+1) for a,b in spans]


def exact_fan_peaks(vertices, src, dst, weights):
    """Minimum peak among shortest fan routes for every pivot."""
    w = list(weights)
    return list(map(max,fan_costs(vertices,w),
                    forced_costs(vertices,src,w), forced_costs(vertices,dst,w)))


def choose_tight(vertices, src, dst, weights, cap):
    """Minimize flips, then peak, then vertex label among feasible pivots.

    Candidate routes use the shortest possible legs to and from a full
    fan. A negative result does not exclude longer paths or other hubs.
    """
    peaks = exact_fan_peaks(vertices,src,dst,weights)
    degree = dict.fromkeys(vertices,0)
    for arcs in (src,dst):
        for a,b in arcs:
            degree[a] += 1
            degree[b] += 1
    best = min(((len(src)+len(dst)-degree[v], h, v)
                for v,h in zip(vertices,peaks) if h<=cap), default=None)
    if best is None:
        return None
    length, h, v = best
    return v,length,h
