"""Render the two decagon routes with the article's fixed base (0,9).

Run python3 draw_diagonal.py [output_directory]. Requires only Matplotlib.
All drawn diagonals come from explicit flips. A separate graph enumeration
checks distances and the bridge in the depth-four graph before plotting.
"""
from pathlib import Path
from itertools import combinations
from collections import deque
import math
import sys

import matplotlib as mpl
mpl.use("Agg")
from matplotlib import pyplot as plt
from matplotlib.patches import Polygon, FancyArrowPatch

mpl.rcParams.update({"font.family": "DejaVu Sans", "font.size": 8,
                     "pdf.fonttype": 42, "hatch.linewidth": 0.45})
OUT = Path(sys.argv[1] if len(sys.argv) > 1 else ".")
OUT.mkdir(exist_ok=True, parents=True)
S = frozenset({(0, 3), (0, 4), (1, 3), (4, 6), (4, 9), (6, 8), (6, 9)})
T = frozenset({(0, 3), (0, 5), (1, 3), (3, 5), (5, 9), (6, 8), (6, 9)})
C = S & T
assert C == {(0, 3), (1, 3), (6, 8), (6, 9)}
moves4 = [((1, 3), (0, 2)), ((0, 3), (2, 4)), ((6, 8), (7, 9)),
          ((6, 9), (4, 7)), ((4, 6), (5, 7)), ((4, 7), (5, 9)),
          ((4, 9), (0, 5)), ((0, 4), (2, 5)), ((2, 4), (3, 5)),
          ((2, 5), (0, 3)), ((0, 2), (1, 3)), ((5, 7), (6, 9)),
          ((7, 9), (6, 8))]
moves5 = [((4, 6), (5, 9)), ((4, 9), (0, 5)), ((0, 4), (3, 5))]


def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def depth(state):
    return max(1 + sum(i <= k < j for i, j in state) for k in range(9))


def route(moves):
    seq = [S]
    for old, new in moves:
        assert old in seq[-1] and new not in seq[-1] and crosses(old, new)
        nxt = seq[-1] - {old} | {new}
        assert len(nxt) == 7 and not any(crosses(a, b) for a, b in combinations(nxt, 2))
        seq.append(nxt)
    assert seq[-1] == T
    return seq


route4, route5 = route(moves4), route(moves5)
U, V = route4[6:8]
assert [depth(s) for s in route4] == [4] * 14
assert [depth(s) for s in route5] == [4, 5, 5, 4]
assert not (U | V) & C and all(C <= s for s in route5)
assert U - V == {(4, 9)} and V - U == {(0, 5)}


def search(h, block=False):
    diagonals = [(a, b) for a, b in combinations(range(10), 2) if 1 < b-a < 9]
    queue = deque([S])
    dist = {S: 0}
    while queue:
        state = queue.popleft()
        if state == T:
            return dist[state]
        for new in diagonals:
            if new in state:
                continue
            conflicts = {old for old in state if crosses(old, new)}
            if len(conflicts) != 1:
                continue
            nxt = (state - conflicts) | {new}
            if nxt in dist or depth(nxt) > h:
                continue
            if block and ((state == U and nxt == V) or (state == V and nxt == U)):
                continue
            dist[nxt] = dist[state] + 1
            queue.append(nxt)
    return None


assert search(4) == 13 and search(5) == 3 and search(4, block=True) is None
ink, blue, warm = "#1b2b40", "#225175", "#983e13"
W, H = 464, 275
fig = plt.figure(figsize=(W / 72, H / 72))
ax = fig.add_axes([0, 0, 1, 1], aspect="equal", xlim=(0, W), ylim=(0, H))
ax.axis("off")


def line(p, q, color=ink, width=.8, style="solid"):
    ax.plot(*zip(p, q), color=color, lw=width, ls=style, solid_capstyle="round")


def text(x, y, string, size=8, color=ink, weight="normal", align="center", italic=False):
    ax.text(x, y, string, color=color, ha=align, va="center", fontsize=size,
            fontweight=weight, fontstyle="italic" if italic else "normal")


def diagram(x, y, state, caption, radius=38):
    points = [(x + radius * math.cos(-math.pi/2 - (2*i+1) * math.pi/10),
               y + radius * math.sin(-math.pi/2 - (2*i+1) * math.pi/10))
              for i in range(10)]
    ax.add_patch(Polygon(points, closed=True, facecolor="#f8fafc", edgecolor=ink, lw=1))
    if state in (U, V):
        vertices = [points[k] for k in (0, 4, 5, 9)]
        ax.add_patch(Polygon(vertices, closed=True, facecolor="#d3e5f1", edgecolor="none"))
    for i, j in sorted(state - C):
        if state in (U, V) and (i, j) in U ^ V:
            line(points[i], points[j], blue, 1.65, (0, (2.5, 1.3)))
        else:
            line(points[i], points[j])
    for i, j in sorted(state & C):
        line(points[i], points[j], warm, 2.0)
    line(points[0], points[9], ink, 2.7)
    for i, (a, b) in enumerate(points):
        text(x + 1.17*(a-x), y + 1.17*(b-y), str(i), 7.1)
    text(x, y-55, caption, 9 if len(caption) == 1 else 7.7, italic=len(caption) == 1)


def draw_row(y, h, states, labels, costs, description):
    text(3, y+60, "h = " + str(h), 9.2, weight="bold", align="left")
    text(39, y+60, description, 8.3, align="left")
    text(W-3, y+60, str(sum(costs)) + " flips", 9, blue, "bold", align="right")
    xs = [49, 171, 293, 415]
    for x, state, name in zip(xs, states, labels):
        diagram(x, y, state, name)
    for x, z, cost in zip(xs, xs[1:], costs):
        ax.add_patch(FancyArrowPatch((x+51, y), (z-51, y), arrowstyle="-|>",
                     color=blue, lw=1.05, mutation_scale=8, shrinkA=0, shrinkB=0))
        text((x+z)/2, y+8.4, str(cost), 8, blue, "semibold")


draw_row(207, 4, [S, U, V, T], ["S", "U", "V", "T"], [6, 1, 6],
         "All four common diagonals are absent at the required flip.")
line((3, 139), (W-3, 139), "#b9c8d2", .55)
draw_row(61, 5, route5, ["S", "Depth 5", "Depth 5", "T"], [1, 1, 1],
         "All four common diagonals can be kept.")
fig.savefig(OUT / "fig3.pdf", metadata={"CreationDate": None, "ModDate": None})
plt.close(fig)
print("Verified both shortest routes and mandatory crossing of U to V at cap 4.")
