"""Preserve a prescribed dissection under exit-specific nonnegative costs.

Use the sibling paths module from the study. The weight of an exit can,
for instance, be the fixed number of exterior triangle visits along a
particular chord. A single weight per exit suffices when its exterior cost
is fixed or bounded above over the queries of interest.
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent / 'paths'))
import protected_paths as pp


def both_weights(s, t, w):
    """Choose weights enforcing the local and full endpoint envelopes jointly."""
    b = max(pp.cost(s), pp.cost(t))
    B = max(pp.cost(s, w), pp.cost(t, w))
    return [max(x, B-b) for x in w]


def _transform(s, t, fixed, w):
    if s == t:
        return [s]
    a, parts = pp.cell(s, fixed)
    b, goal = pp.cell(t, fixed)
    assert parts.keys() == goal.keys()
    path = [s]

    def update(base, x):
        steps = _transform(parts[x], goal[x], fixed, w)
        for u in steps[1:]:
            parts[x] = u
            path.append(pp.plug(base, parts))

    for x in parts:
        if pp.cost(parts[x], w) > pp.cost(goal[x], w):
            update(a, x)
    heights = {x: pp.cost(u, w) for x, u in parts.items()}
    square = (len(heights) - 2)**2
    linear = 6 * pp.fuel(heights)
    middle = pp.slide(a, b) if square <= linear else pp.weighted(a, b, heights)
    assert len(middle)-1 <= min(square, linear)
    path.extend(pp.plug(u, parts) for u in middle[1:])
    for x in parts:
        if parts[x] != goal[x]:
            update(b, x)
    ids = pp.leaves(s)
    peak = max(pp.cost(s, w), pp.cost(t, w))
    assert len(path)-1 <= 6 * (2*(len(ids)-1) + sum(w[i] for i in ids) - peak)
    return path


def transform(s, t, fixed, w):
    """Return all states, including s and t, within weighted peak plus one.

    Leaves are consecutive integers starting at zero. Each (i,j) in fixed
    denotes a proper internal diagonal common to s and t. The list w is
    indexed by exit i = 0,...,n-1. Each element is a nonnegative integer.
    A constant offset on all leaves can be removed before planning.
    """
    n = len(w)
    if n < 1 or pp.leaves(s) != tuple(range(n)) or pp.leaves(t) != tuple(range(n)):
        raise ValueError("The ordered leaves and weight list must agree.")
    if any(type(x) is not int or x < 0 for x in w):
        raise ValueError("Exit weights must be nonnegative integers.")
    fixed = set(fixed)
    if not fixed <= pp.diagonals(s) & pp.diagonals(t):
        raise ValueError("Every prescribed diagonal must occur in both endpoints.")
    base = min(w)
    return _transform(s, t, fixed, [x-base for x in w])
