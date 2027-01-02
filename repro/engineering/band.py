"""Cap-screened pivot selection on the feasible interval of inner pivots."""


def outer_limit(w, cap, forward):
    n = len(w)
    for i in range(max(1,cap-max(w)), min(n,cap)+1):
        score = i + (w[i-1] if forward else w[n-i])
        if score >= cap:
            return i-int(score>cap)
    return n-1


def height(w, k, radius):
    n = len(w)
    # A term more than radius positions from k cannot beat k or n-k.
    z = max(w[k-1]+k if k else 0,w[k]+n-k if k<n else 0)
    for i in range(max(0,k-radius-1),k-1):
        a = w[i]+i+2
        if a>z:
            z = a
    for i in range(k+1,min(n,k+radius+1)):
        a = w[i]+n+1-i
        if a>z:
            z = a
    return z-int(k==0 or k==n)


def band_pivot(vertices, src, dst, weights, cap):
    """Weights are a random-access sequence. Preserve peak and label ties."""
    w = weights
    n = len(w)
    if 2*cap<n:
        return None
    hi = min(n-1,outer_limit(w,cap,True))
    lo = max(1,n-outer_limit(w,cap,False))
    radius = max(w)
    ends = []
    if cap>=n-1:
        for k in (0,n):
            if height(w,k,radius)<=cap:
                ends.append(k)
    if lo>hi and not ends:
        return None
    degree = dict.fromkeys(vertices,0)
    for arcs in (src,dst):
        for a,b in arcs:
            degree[a] += 1
            degree[b] += 1
    best = -1
    pivots = []
    for candidates in (ends,range(lo,hi+1)):
        for k in candidates:
            val = degree[vertices[k]]
            if val>best:
                best = val
                pivots = [k]
            elif val==best:
                pivots.append(k)
    if len(pivots)*min(n,2*radius+2)<=n:
        cost,k = min((height(w,k,radius),k) for k in pivots)
    else:
        suffix = [0]*(n+2)
        z = 0
        for j in range(n-1,-1,-1):
            x = w[j]+n+1-j
            if x>z:
                z = x
            suffix[j] = z
        # Scan the same ordered prefix once, even when multiple pivots tie.
        k,cost = -1,cap+1
        upto = x = 0
        inward = [u for u in pivots if 0<u<n]
        for u in inward:
            while upto<u-1:
                y = w[upto]+upto+2
                if y>x:
                    x = y
                upto += 1
            candidate = max(x,w[u-1]+u,w[u]+n-u,suffix[u+1])
            if candidate<cost:
                cost,k = candidate,u
        for u in ends:
            if degree[vertices[u]]==best:
                cost,k = min((cost,k),(height(w,u,radius),u))
    return vertices[k], len(src)+len(dst)-best, cost
