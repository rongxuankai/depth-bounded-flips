"""Compute the minimum peak for every possible fixed entry in linear time.

Triangle vertices are 0,...,N-1 in cyclic order. Each row b corresponds to
the side from b to (b+1) mod N. Every path keeps its own entry side fixed.
Inputs must already be valid triangulations of the same convex polygon.
"""
from typing import NamedTuple
from rooted_flips import Triangulation, minimum_peak


class Entry(NamedTuple):
    first_depth: int
    second_depth: int
    peak: int


def entry_depths(tree):
    """Depths at every base from two passes over a fixed triangle hierarchy."""
    n = tree.n
    lower, upper = [0]*n, [0]*n
    depths = [0]*(n+1)
    for k in reversed(tree.order):
        lower[k] = 1 + max(lower[tree.left[k]], lower[tree.right[k]])
    depths[n] = lower[tree.root]
    # upper[k] counts the longest path just outside triangle k.
    # The original base side contributes zero triangles.
    for k in tree.order:
        a, b = tree.left[k], tree.right[k]
        for child, other, side in ((a,b,k-1), (b,a,k)):
            exterior = 1 + max(upper[k], lower[other])
            if child:
                upper[child] = exterior
            else:
                depths[side] = exterior
    return depths


def all_bases(first, second):
    """Compute all entries with at most one fixed-base component test."""
    N = len(first)+2
    if N < 3 or len(first) != len(second):
        raise ValueError('Expected two triangulations of the same N-gon, N >= 3')
    a, b = entry_depths(Triangulation(first)), entry_depths(Triangulation(second))
    peaks = [max(x,y) for x,y in zip(a,b)]
    low = min(peaks)
    if peaks.count(low) == 1:
        k = peaks.index(low)

        def reroot(mesh):
            # Start the relabeling at the end of the chosen base.
            return Triangulation([tuple((i-k-1) % N for i in t) for t in mesh])

        peaks[k] = minimum_peak(reroot(first), reroot(second))
    return [Entry(x,y,h) for x,y,h in zip(a,b,peaks)]


if __name__ == '__main__':
    import argparse
    import json
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('input', type=argparse.FileType('r', encoding='utf8'),
                   help='JSON object with triangle lists first and second')
    data = json.load(p.parse_args().input)
    profile = all_bases(data['first'], data['second'])
    print('side_a side_b depth_first depth_second minimum_peak')
    for i, row in enumerate(profile):
        print(i, (i+1) % len(profile), *row)
    best = min(e.peak for e in profile)
    print('Optimal entry indices:', [i for i,e in enumerate(profile) if e.peak == best])
