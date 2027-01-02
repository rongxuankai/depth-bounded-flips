#!/usr/bin/env python3
"""Replay protected, fan, Delaunay and small shortest paths on planar meshes."""
import argparse
import csv
import gzip
import io
import json
from collections import deque
from functools import cache
from itertools import combinations
from math import comb, cos, sin, sqrt, tau
from pathlib import Path
from random import Random
from statistics import median
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / 'paths'))
import protected_paths as pp


def edge(a, b):
    return (a, b) if a < b else (b, a)


def boundary(v):
    return {edge(x, y) for x, y in zip(v, v[1:] + v[:1])}


def orient(p, q, r):
    return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])


def incircle(a, b, c, d):
    # Positive if d lies inside the circumcircle of CCW triangle abc.
    def row(p):
        x, y = p[0] - d[0], p[1] - d[1]
        return x, y, x*x + y*y
    x, y, u = row(a)
    s, t, v = row(b)
    h, k, w = row(c)
    return u*(s*k - t*h) - v*(x*k - y*h) + w*(x*t - y*s)


def coordinates(n, seed, stretch):
    rng = Random(90000 + seed)
    inner = []
    for i in range(n+1):
        theta = tau * i / (n+1)
        radius = 10_000_000 + 2*rng.randint(-80, 80)
        x, y = radius*cos(theta), radius*sin(theta)
        assert all(abs(abs(v - round(v)) - 0.5) > 1e-6 for v in (x, y))
        inner.append((stretch * round(x), round(y)))
    # All remaining predicates use integer coordinates.
    for i, q in enumerate(inner):
        p = inner[i-1]
        assert orient(p, q, (0, 0)) > 0
        assert all(orient(p, q, r) > 0 for r in inner if r != p and r != q)
    assert len(set(inner)) == len(inner)
    return [(m*x, m*y) for m in (4, 5) for x, y in inner]


@cache
def catalan(k):
    return comb(2*k, k) // (k+1)


def draw(parts, model, rng):
    m = len(parts)
    if m == 1:
        return parts[0]
    if model == 'balanced':
        k = rng.randint((m+2)//3, 2*m//3)
    elif model == 'uniform':
        rank = rng.randrange(catalan(m-1))
        for k in range(1, m):
            rank -= catalan(k-1) * catalan(m-k-1)
            if rank < 0:
                break
    elif model == 'half':
        k = m//2
    elif model == 'comb':
        k = 1
    else:
        raise ValueError(model)
    return draw(parts[:k], model, rng), draw(parts[k:], model, rng)


def instance(n, model, seed):
    x = n//16
    assert x*16 == n
    fixed = {(2*x, 6*x), (3*x, 5*x), (10*x, 14*x)}
    rng = Random(seed)

    def tree(left, right, target):
        if left+1 == right:
            return left
        items = []
        i = left
        while i < right:
            j = max((b for a, b in fixed if i == a and b < right), default=i+1)
            items.append(tree(i, j, target))
            i = j
        if model != 'swap':
            return draw(items, model, rng)
        if left != 0:
            tall = (left < n//2) != target
            return draw(items, 'comb' if tall else 'half', rng)
        # Keep one attachment shallow on the base side when it is tall.
        # At the other endpoint reverse the roles of the two attachments.
        a = draw(items[:2*x], 'half', rng)
        c = draw(items[-2*x:], 'half', rng)
        lft, rgt = items[2*x], items[-2*x-1]
        middle = items[2*x+1:-2*x-1]
        assert len(middle) == 4*x
        if target:
            for u in middle:
                lft = lft, u
        else:
            for u in reversed(middle):
                rgt = u, rgt
        return (a, lft), (rgt, c)
    return tree(0, n, False), tree(0, n, True), fixed


def levels(diags, n):
    delta = [0]*(n+1)
    for a, b in diags:
        delta[a] += 1
        delta[b] -= 1
    d, answer = 1, []
    for i in range(n):
        d += delta[i]
        answer.append(d)
    return tuple(answer)


def schedule(n, fixed, start, end):
    # Only diagonal sets are used to recover cells and attachment order.
    def branch(a, b):
        children = [(u, v) for u, v in sorted(fixed) if a <= u < v <= b and (a, b) != (u, v)]
        cuts = [(u, v) for u, v in children if not any(
            x <= u and y >= v and (x, y) != (u, v) for x, y in children)]
        vertices = [j for j in range(a, b+1) if not any(x < j < y for x, y in cuts)]
        inside = set(combinations(vertices, 2)) - boundary(vertices)
        before, after = [], []
        for u, v in cuts:
            def height(edges):
                ds = {(i-u, j-u) for i, j in edges if u <= i < j <= v and (u, v) != (i, j)}
                return max(levels(ds, v-u))
            tasks = before if height(start) > height(end) else after
            tasks.extend(branch(u, v))
        return before + [(vertices, start & inside, end & inside)] + after
    tasks = branch(0, n)
    assert len(tasks) == len(fixed) + 1
    assert all(len(s) == len(t) == len(v)-3 for v, s, t in tasks)
    return tasks


def links(vertices, diagonals):
    neighbors = {a: set() for a in vertices}
    for a, b in boundary(vertices) | set(diagonals):
        neighbors[a].add(b)
        neighbors[b].add(a)
    return neighbors


def hub_path(vertices, start, p, pivot=None):
    # Lawson flips when pivot is None, degree-increasing flips otherwise.
    diagonals = set(start)
    adj = links(vertices, diagonals)
    moves = []
    while True:
        for a, b in sorted(diagonals):
            c, d = sorted(adj[a] & adj[b])
            if pivot is None:
                (i, j) = (c, d) if a < c < b else (d, c)
                det = incircle(p[a], p[i], p[b], p[j])
                assert orient(p[a], p[i], p[b]) > 0 and det != 0
                if det < 0:
                    continue
            elif pivot not in (c, d):
                continue
            moves.append(((a, b), (c, d)))
            diagonals.remove((a, b))
            diagonals.add((c, d))
            adj[a].remove(b)
            adj[b].remove(a)
            adj[c].add(d)
            adj[d].add(c)
            break
        else:
            if pivot is not None:
                assert all(pivot in e for e in diagonals)
            return moves, diagonals


def via(vertices, s, t, p, pivot):
    a, f = hub_path(vertices, s, p, pivot)
    b, g = hub_path(vertices, t, p, pivot)
    assert f == g
    return a + [(y, x) for x, y in reversed(b)]


def apply(diagonals, move):
    old, new = move
    assert new not in diagonals
    diagonals.remove(old)
    diagonals.add(new)


def fan(vertices, s, t, p, current, n):
    def degree_sum(v):
        return sum(v in e for ds in (s, t) for e in ds)
    best = max(map(degree_sum, vertices))
    def option(pivot):
        moves = via(vertices, s, t, p, pivot)
        assert len(moves) == 2*len(s)-best
        diags = set(current)
        peak = max(levels(diags, n))
        for move in moves:
            apply(diags, move)
            peak = max(peak, max(levels(diags, n)))
        return peak, pivot, moves
    return min(option(v) for v in vertices if degree_sum(v) == best)[2]


def baseline(n, tasks, start, end, p, method):
    current = set(start)
    moves = []
    for v, s, t in tasks:
        if s == t:
            continue
        if method == 'fan':
            part = fan(v, s, t, p, current, n)
        elif method == 'lawson':
            part = via(v, s, t, p, None)
        elif method == 'shortest':
            part = shortest(v, s, t)
        else:
            raise ValueError(method)
        for move in part:
            apply(current, move)
        moves.extend(part)
    assert current == end
    return moves


@cache
def neighbors(m, state):
    adj = links(list(range(m)), state)
    result = []
    for a, b in sorted(state):
        c, d = sorted(adj[a] & adj[b])
        child = (state - {(a, b)}) | {(c, d)}
        result.append((child, (a, b), (c, d)))
    return result


def shortest(vertices, s, t):
    """Unweighted BFS in a single cell, with no depth restriction."""
    index = {v: i for i, v in enumerate(vertices)}
    def local(ds):
        return frozenset((index[a], index[b]) for a, b in ds)
    def original(pair):
        a, b = pair
        return vertices[a], vertices[b]
    start, target = local(s), local(t)
    pred = {start: None}
    queue = deque([start])
    while target not in pred:
        u = queue.popleft()
        for v, old, new in neighbors(len(vertices), u):
            if v not in pred:
                pred[v] = u, old, new
                queue.append(v)
    moves = []
    u = target
    while u != start:
        u, old, new = pred[u]
        moves.append((original(old), original(new)))
    return moves[::-1]


def root_first(tasks, moves):
    """Keep the exact cell flip lists but visit parents before children."""
    owner = {}
    for vertices, _, _ in tasks:
        for d in set(combinations(vertices, 2)) - boundary(vertices):
            assert d not in owner
            owner[d] = vertices[0], -vertices[-1]
    assert all(owner[x] == owner[y] for x, y in moves)
    return sorted(moves, key=lambda move: owner[move[0]])


class Mesh:
    """CCW directed halfedges, an explicit triangulated collar and true chords."""

    def __init__(self, p, n, start):
        self.n = n
        self.p = p
        self.m = m = n+1
        self.third = [[-1]*(2*m) for _ in p]
        self.min_quality = 1.0
        self.triangles = set()
        # Every three-cycle in a triangulated convex polygon is a face.
        adj = links(list(range(m)), start)
        for a in range(m):
            for b in adj[a]:
                if a < b:
                    for c in adj[a] & adj[b]:
                        if b < c:
                            self.add(a, b, c)
        assert len(self.triangles) == m-2
        for i in range(m):
            j = (i+1) % m
            self.add(j, i, j+m)
            self.add(i, i+m, j+m)
        self.validate(start)
        self.rays = [self.chord(j) for j in range(n)]

    def add(self, a, b, c):
        p, q, r = self.p[a], self.p[b], self.p[c]
        area2 = orient(p, q, r)
        assert area2 > 0
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            assert self.third[i][j] == -1
            self.third[i][j] = k
        tri = tuple(sorted((a, b, c)))
        assert tri not in self.triangles
        self.triangles.add(tri)
        if max(tri) < self.m:
            def squared(u, v):
                return (u[0]-v[0])**2 + (u[1]-v[1])**2
            denom = squared(p, q) + squared(q, r) + squared(r, p)
            self.min_quality = min(self.min_quality, 2*sqrt(3)*area2/denom)

    def remove(self, a, b, c):
        assert max(a, b, c) < self.m
        self.triangles.remove(tuple(sorted((a, b, c))))
        for i, j, k in ((a, b, c), (b, c, a), (c, a, b)):
            assert self.third[i][j] == k
            self.third[i][j] = -1

    def validate(self, diagonals):
        """Check areas, edge incidences and the actual patch diagonal set."""
        m = self.m
        assert len(self.triangles) == 3*m-2
        p = self.p
        area = sum(abs(orient(p[a], p[b], p[c])) for a, b, c in self.triangles)
        assert area == sum(orient((0, 0), p[i+m], p[(i+1)%m+m]) for i in range(m))
        outer = {(i+m, (i+1)%m+m) for i in range(m)}
        directed = {(i, j) for i in range(2*m) for j in range(2*m)
                    if self.third[i][j] >= 0}
        assert {(a, b) for a, b in directed if (b, a) not in directed} == outer
        assert {(a, b) for a, b in directed if a < b < m} == (
            diagonals | boundary(list(range(m))))

    def flip(self, move, fixed):
        old, new = move
        assert old not in fixed
        a, b = old
        c, d = self.third[a][b], self.third[b][a]
        assert min(c, d) >= 0 and max(c, d) < self.m
        assert edge(c, d) == new
        assert self.third[c][d] == self.third[d][c] == -1
        p, q, r, s = (self.p[i] for i in (a, b, c, d))
        assert orient(p, q, r)*orient(p, q, s) < 0
        assert orient(r, s, p)*orient(r, s, q) < 0
        self.remove(a, b, c)
        self.remove(b, a, d)
        self.add(c, d, b)
        self.add(d, c, a)

    def chord(self, j):
        # Double all coordinates, including both side midpoints. The chord
        # extends to the two intersections of this line with the outer ring.
        m, p = self.m, self.p
        def twice_midpoint(a, b):
            return p[a][0]+p[b][0], p[a][1]+p[b][1]
        lo, hi = twice_midpoint(0, self.n), twice_midpoint(j, j+1)
        values = [orient(lo, hi, (2*x, 2*y)) for x, y in p]
        assert all(values)
        signs = [v > 0 for v in values]
        assert signs[self.n] and not signs[0] and not signs[j] and signs[j+1]
        outer = [(i+m, (i+1)%m+m) for i in range(m)]
        entry, = ((a, b) for a, b in outer if signs[a] and not signs[b])
        leave, = ((b, a) for a, b in outer if not signs[a] and signs[b])
        return entry, leave, signs

    def trace(self, j):
        """Return face triples in order, suitable for inspecting individual walks."""
        (a, b), end, signs = self.rays[j]
        faces = []
        while (c := self.third[a][b]) >= 0:
            faces.append((a, b, c))
            if signs[c]:
                a = c
            else:
                b = c
        assert (a, b) == end
        return faces

    def walks(self):
        # Entry halfedge (a,b) has signs (+,-). Triangle (a,b,c) is CCW.
        # At the other crossed side, carry this invariant into the next face.
        third, m = self.third, self.m
        result = []
        collar = []
        for j, ((a, b), end, signs) in enumerate(self.rays):
            visits = inside = 0
            while (c := third[a][b]) >= 0:
                visits += 1
                if a < m and b < m:
                    if c < m:
                        if inside == 0:
                            assert (a, b) == (self.n, 0)
                        inside += 1
                    else:
                        assert (a, b) == (j+1, j)
                if signs[c]:
                    a = c
                else:
                    b = c
            assert (a, b) == end and 0 < inside < visits
            result.append(inside)
            collar.append(visits-inside)
        return tuple(result), tuple(collar)


def replay(p, n, fixed, start, end, b, moves, run_id, writer):
    mesh = Mesh(p, n, start)
    current = set(start)
    endpoint_quality = min(mesh.min_quality, Mesh(p, n, end).min_quality)
    bad_queries = bad_states = total = peak = mesh_peak = 0
    for step, move in enumerate([None] + moves):
        if move is not None:
            mesh.flip(move, fixed)
            apply(current, move)
        assert fixed <= current
        assert all(mesh.third[a][b] >= 0 and mesh.third[b][a] >= 0 for a, b in current)
        inside, collar = mesh.walks()
        assert inside == levels(current, n)
        if step == 0:
            outside = collar
        assert outside == collar
        state_peak = max(inside)
        if state_peak > peak:
            peak = state_peak
            peak_step, peak_exit = step, inside.index(peak)+1
        mesh_peak = max(mesh_peak, max(a+c for a, c in zip(inside, collar)))
        total += sum(inside)
        bad_states += state_peak > b+1
        bad_queries += sum(d > b+1 for d in inside)
        change = ['']*4 if not move else [*move[0], *move[1]]
        writer.writerow([run_id, step, *change, state_peak, bytes(inside).hex()])
    mesh.validate(end)
    assert current == end and peak >= b
    states = 1+len(moves)
    return dict(flips=len(moves), peak=peak, excess=peak-b, peak_step=peak_step,
                peak_exit=peak_exit, bad_states=bad_states, bad_walks=bad_queries,
                walks=n*states, patch_visits=total, outside_visits=states*sum(outside),
                mesh_peak=mesh_peak, outside_hex=bytes(outside).hex(),
                quality_end=f'{endpoint_quality:.9f}', quality_min=f'{mesh.min_quality:.9f}')


def paths(n, model, seed, stretch):
    s, t, fixed = instance(n, model, seed)
    p = coordinates(n, seed, stretch)
    start, end = pp.diagonals(s), pp.diagonals(t)
    tasks = schedule(n, fixed, start, end)
    methods = {'protected': list(pp.flips(pp.protected(s, t, fixed)))}
    methods['parent_first'] = root_first(tasks, methods['protected'])
    for method in ['fan', 'lawson'] + (['shortest'] if n == 16 else []):
        methods[method] = baseline(n, tasks, start, end, p, method)
    b = max(max(levels(ds, n)) for ds in (start, end))
    assert b == max(pp.cost(s), pp.cost(t))
    return p, fixed, start, end, methods, b


def run_case(params):
    n, model, seed, stretch = params
    p, fixed, start, end, methods, b = paths(*params)
    inputs = dict(n=n, model=model, seed=seed, stretch=stretch, coordinates=p,
                  fixed=sorted(fixed), start=sorted(start), end=sorted(end))
    rows = []
    buf = io.StringIO()
    writer = csv.writer(buf, lineterminator='\n')
    for method, moves in methods.items():
        run_id = f'{n}-{model}-{seed}-{stretch}-{method}'
        row = dict(run_id=run_id, n=n, model=model, seed=seed, stretch=stretch,
                   method=method, b=b, missing=len(end-start))
        row.update(replay(p, n, fixed, start, end, b, moves, run_id, writer))
        if method == 'protected':
            assert row['excess'] <= 1
        if 'shortest' in methods:
            assert len(end-start) <= len(methods['shortest']) <= len(moves)
        rows.append(row)
    return inputs, rows, buf.getvalue().encode('ascii')


def plan():
    for n in (16, 32, 64, 96):
        for model in ('balanced', 'uniform', 'swap'):
            for seed in range(1 if model == 'swap' else 20):
                for stretch in (1, 2):
                    yield n, model, seed, stretch


def table(rows):
    output = io.StringIO()
    writer = csv.DictWriter(output, fieldnames=list(rows[0]), lineterminator='\n')
    writer.writeheader()
    writer.writerows(rows)
    return output.getvalue().encode('ascii')


def summary(rows):
    groups = {}
    for r in rows:
        key = (r['n'], r['model'], r['stretch'], r['method'])
        groups.setdefault(key, []).append(r)
    result = []
    for (n, model, stretch, method), records in groups.items():
        def mid(label):
            return median(r[label] for r in records)
        result.append(dict(n=n, model=model, stretch=stretch, method=method,
                           cases=len(records), median_b=mid('b'), median_flips=mid('flips'),
                           median_peak=mid('peak'), median_excess=mid('excess'),
                           max_excess=max(r['excess'] for r in records),
                           violations=sum(r['excess'] > 1 for r in records),
                           walks=sum(r['walks'] for r in records),
                           bad_walks=sum(r['bad_walks'] for r in records)))
    return result


def main():
    if not __debug__:
        raise RuntimeError('Keep assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--write', action='store_true', help='replace saved tables')
    parser.add_argument('--workers', type=int, default=1, help='parallel workers')
    args = parser.parse_args()
    rows, inputs = [], []
    header = b'run_id,step,removed_a,removed_b,added_a,added_b,peak,inside_hex\n'
    filename = HERE / 'states.csv.gz'
    if args.workers > 1:
        from concurrent.futures import ProcessPoolExecutor
        pool = ProcessPoolExecutor(args.workers)
        results = pool.map(run_case, plan())
    else:
        results = map(run_case, plan())
    def compare_or_write(stream, data):
        if args.write:
            stream.write(data)
        elif stream.read(len(data)) != data:
            raise ValueError('Saved data differ from replay')
    with gzip.GzipFile(filename, mode='wb' if args.write else 'rb',
                       compresslevel=6, mtime=0) as stream:
        compare_or_write(stream, header)
        for instance_data, records, states in results:
            inputs.append(instance_data)
            rows.extend(records)
            compare_or_write(stream, states)
        if not args.write:
            assert stream.read(1) == b''
    if args.workers > 1:
        pool.shutdown()
    # The stretch is affine. An unchanged sequence of flips has identical
    # visit counts (the geometric quality measure can differ).
    matched = {}
    for r in rows:
        if r['method'] != 'lawson':
            key = r['n'], r['model'], r['seed'], r['method']
            metrics = tuple(r[k] for k in (
                'flips', 'peak', 'bad_states', 'bad_walks', 'patch_visits', 'outside_hex', 'mesh_peak'))
            if r['stretch'] == 1:
                matched[key] = metrics
            else:
                assert matched.pop(key) == metrics
    assert not matched
    input_lines = ''.join(json.dumps(x, separators=(',', ':'))+'\n' for x in inputs)
    tables = [('inputs.jsonl', input_lines.encode('ascii')),
              ('runs.csv', table(rows)), ('summary.csv', table(summary(rows)))]
    for name, data in tables:
        with (HERE / name).open('wb' if args.write else 'rb') as stream:
            compare_or_write(stream, data)
            if not args.write:
                assert stream.read(1) == b''
    print('Runs', len(rows), 'states', sum(r['flips']+1 for r in rows),
          'walks', sum(r['walks'] for r in rows),
          'patch visits', sum(r['patch_visits'] for r in rows),
          'outside visits', sum(r['outside_visits'] for r in rows))


if __name__ == '__main__':
    main()
