"""Depth-constrained flips for two triangulations of the same convex polygon.

Each input is a list of triangles on cyclically numbered vertices 0 through n.
The fixed base is (0,n). Triangle order and winding do not matter.
This is a trusted-input algorithm, not a geometric triangulation validator.
"""
from typing import NamedTuple


class Record(NamedTuple):
    kind: str
    numbers: tuple
    children: tuple  # indices, never copies of child labels


class Label(NamedTuple):
    root: int
    records: list


def same_label(first, second):
    """Compare only the reachable records. Table order need not agree."""
    pending = [(first.root, second.root)]
    while pending:
        i, j = pending.pop()
        a, b = first.records[i], second.records[j]
        if a.kind != b.kind or a.numbers != b.numbers:
            return False
        pending.extend(zip(a.children, b.children))
    return True


class Triangulation:
    """An ordered triangle hierarchy, prepared without a diagonal dictionary."""

    def __init__(self, triangles, base=None):
        n = self.n = len(triangles) + 1
        if n < 2 or (base is not None and tuple(base) != (0, n)):
            raise ValueError("Expected the fixed base (0,n) of a polygon with n+1 vertices")
        # Node k is the triangle (i,k,j) with i < k < j. Index 0 is a
        # shared boundary-side sentinel. A subtree spans j-i boundary sides.
        span = self.span = [1] + [0] * (n-1)
        for face in triangles:
            i, k, j = sorted(face)
            if not (0 <= i < k < j <= n) or span[k]:
                raise ValueError("Invalid triangle or repeated split")
            span[k] = j-i

        # Inorder is 1,...,n-1, and each parent has larger span than either
        # child. The max Cartesian tree of the span array is this hierarchy.
        left = self.left = [0] * n
        right = self.right = [0] * n
        spine = []
        for k in range(1, n):
            last = 0
            while spine and span[spine[-1]] < span[k]:
                last = spine.pop()
            left[k] = last
            if spine:
                right[spine[-1]] = k
            spine.append(k)
        self.root = spine[0]

        # A parent-before-child order also gives a bottom-up order by reversal.
        level = self.level = [0] * n
        order = self.order = [self.root]
        for k in order:
            if span[k] != span[left[k]] + span[right[k]]:
                raise ValueError("Inconsistent subpolygon sizes")
            for child in (left[k], right[k]):
                if child:
                    level[child] = level[k] + 1
                    order.append(child)
        self.depth = 1 + max(level)

    def side_depths(self):
        """One depth for each side (i,i+1), in increasing order of i."""
        values = [0] * self.n
        for k in self.order:
            if not self.left[k]:
                values[k-1] = self.level[k]+1
            if not self.right[k]:
                values[k] = self.level[k]+1
        return values

    def component_label(self, h):
        """Return a structural label at cap h, or None for an illegal endpoint."""
        if h < self.depth:
            return None
        if h >= self.n - 1:
            return Label(0, [Record("F", (self.n,), ())])

        powers = [1]
        for _ in range(h):
            powers.append(min(4*self.n+1, 2*powers[-1]))
        L, R, s = self.left, self.right, self.span
        records = [None] * self.n
        records[0] = Record("F", (1,), ())

        def light(k, cap):
            return records[k].kind == "F" and s[k] <= powers[cap-1]

        def read(k):
            cap = h - self.level[k]
            a, b = L[k], R[k]
            free = Record("F", (s[k],), ())
            if cap <= 3:
                if cap == 3 and s[a] > 2 and s[b] > 2:
                    return Record("D", (), (a, b))
                return free
            if light(b, cap-1):
                if not a:
                    return free
                x, mid, z = s[L[a]], R[a], s[b]
            elif light(a, cap-1):
                if not b:
                    return free
                x, mid, z = s[a], L[b], s[R[b]]
            else:
                return Record("D", (), (a, b))

            q = powers[cap-4]
            y = s[mid]
            if not light(mid, cap-2):
                if x > 2*q and z > 2*q:
                    return Record("T", (x,z), (mid,))
                if x <= 2*q:
                    x, y = x+s[L[mid]], s[R[mid]]
                else:
                    y, z = s[L[mid]], s[R[mid]]+z
            if x > 3*q and z > 3*q and y > q:
                return Record("U", (x,y,z), ())
            return free

        for k in reversed(self.order):
            records[k] = read(k)
        return Label(self.root, records)


def reachable(first, second, h):
    """Inputs are two prepared Triangulation objects and the inclusive cap."""
    if first.n != second.n:
        raise ValueError("The polygons must have the same number of sides")
    if h < max(first.depth, second.depth):
        return False
    if h >= first.n-1:
        return True
    return same_label(first.component_label(h), second.component_label(h))


def minimum_peak(first, second):
    """Least possible maximum depth over all flip paths, including endpoints."""
    start = max(first.depth, second.depth)
    return start if reachable(first, second, start) else start+1


if __name__ == "__main__":
    import argparse
    import json
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("input", nargs="?", type=argparse.FileType("r", encoding="utf-8"),
                        help="JSON with fields first, second and optional base")
    parser.add_argument("--cap", type=int, nargs="+", help="one or more integer depth caps")
    args = parser.parse_args()
    if args.input is None:
        data = {"first": [(0,3,6), (0,1,3), (1,2,3), (3,4,6), (4,5,6)],
                "second": [(0,2,6), (0,1,2), (2,4,6), (2,3,4), (4,5,6)]}
        caps = args.cap or [3, 4]
    else:
        data = json.load(args.input)
        caps = args.cap or []
    a = Triangulation(data["first"], data.get("base"))
    b = Triangulation(data["second"], data.get("base"))
    print("Depths:", a.depth, b.depth)
    for cap in caps:
        print(f"Connected at cap {cap}:", reachable(a, b, cap))
    print("Minimum peak:", minimum_peak(a, b))
