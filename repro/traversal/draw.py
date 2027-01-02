"""Render the geometric replay and a sampled terrain cavity as a vector PDF."""
import csv
from pathlib import Path
import gzip
from itertools import combinations
import sys

import matplotlib as mpl
mpl.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.patches import Polygon, Rectangle

from experiment import HERE, Mesh, paths, orient

ink, blue, rust = '#1b2b40', '#225175', '#983e13'
ice, sand = '#b9d9ec', '#ffdfbe'
grey, grid = '#53667c', '#d7dfe6'
mpl.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 8,
                     'pdf.fonttype': 42, 'mathtext.fontset': 'dejavusans'})

width, height = 435, 163
fig = plt.figure(figsize=(width/72, height/72))
ax = fig.add_axes([0, 0, 1, 1], aspect='equal', xlim=(0, width), ylim=(0, height))
ax.set_axis_off()


def line(a, b, color=ink, weight=.6, style='-', z=2):
    ax.plot(*zip(a, b), lw=weight, color=color, ls=style, solid_capstyle='round', zorder=z)


def label(x, y, text, align='center', color=ink, size=8, bold=False):
    ax.text(x, y, text, ha=align, va='center', color=color, fontsize=size,
            weight='bold' if bold else 'normal', zorder=10)


def walk():
    n = 16
    p, fixed, start, _, methods, b = paths(n, 'balanced', 0, 1)
    mesh = Mesh(p, n, start)
    for move in methods['protected'][:4]:
        mesh.flip(move, fixed)
    j = 3
    visited = {tuple(sorted(f)) for f in mesh.trace(j)}
    inside, outside = mesh.walks()
    assert inside[j] == max(inside) == b+1 == 8 and outside[j] == 6
    assert len(visited) == 14
    center = 61, 87

    def place(q):
        return tuple(o + v*50/50_000_000 for o, v in zip(center, q))
    pts = [place(q) for q in p]
    for f in sorted(mesh.triangles):
        patch = max(f) <= n
        shade = (ice if patch else sand) if f in visited else ('white' if patch else '#f1f4f7')
        ax.add_patch(Polygon([pts[i] for i in f], facecolor=shade, edgecolor=ink if patch else grey,
                             lw=.55 if patch else .36, zorder=1+int(patch)))
    for i, jj in sorted(fixed):
        line(pts[i], pts[jj], blue, 1.9, z=4)
    line(pts[n], pts[0], ink, 2.3, z=4)
    line(pts[j], pts[j+1], ink, 1.3, z=4)
    for a, c, name in ((0, n, '$e_0$'), (j, j+1, '$e_4$')):
        x, y = [o + 1.42*((s+t)/2-o) for o, s, t in zip(center, pts[a], pts[c])]
        label(x, y, name, size=8.2)

    # Clip the actual midpoint line against the first and last outer edges.
    def midpoint(a, c):
        return tuple((u+v)//2 for u, v in zip(p[a], p[c]))
    lo, hi = midpoint(0, n), midpoint(j, j+1)

    def intersection(edge):
        a, c = [p[i] for i in edge]
        h, k = orient(lo, hi, a), orient(lo, hi, c)
        assert h*k < 0
        return place(tuple((h*r-k*s)/(h-k) for s, r in zip(a, c)))
    source, target, _ = mesh.rays[j]
    q, r = intersection(source), intersection(target)
    line(q, r, 'white', 2.35, z=5)
    line(q, r, rust, 1.27, z=6)
    ax.annotate('', xy=r, xytext=q,
                arrowprops=dict(arrowstyle='-|>', color=rust, lw=1.2, mutation_scale=9,
                                shrinkA=0, shrinkB=0), zorder=7)
    label(61, 155, '(a)  Fixed exterior', bold=True)
    for x, shade, desc in ((2, ice, '8 in patch'), (65, sand, '6 in collar')):
        ax.add_patch(Rectangle((x, 17.5), 8, 7, fc=shade, ec=ink, lw=.45))
        label(x+11, 21, desc, 'left', size=7.85)
    line((2, 6.5), (12, 6.5), blue, 1.9)
    label(17, 6.5, 'Fixed diagonals', 'left', size=7.85)


def terrain():
    folder=HERE.parent/'survey'
    with (folder/'nodes.csv').open() as f:
        nodes={int(r['id']):(4*int(r['col']),-5*int(r['row'])) for r in csv.DictReader(f)}
    with (folder/'cavities.csv').open() as f:
        c=next(r for r in csv.DictReader(f) if r['vertex']=='354')
    v=list(map(int,c['ring'].split()))
    v=v[1:]+v[:1]
    xy=[nodes[k] for k in v]
    tr={'shortest':[],'planned':[]}
    with gzip.open(folder/'states.csv.gz','rt') as f:
        for r in csv.DictReader(f):
            if (r['vertex'],r['entry'])==('354','1') and r['method'] in tr:
                tr[r['method']].append(r)
    def remap(key):
        return {tuple(sorted((int(i)-1)%8 for i in e.split('-'))) for e in c[key].split()}
    common=remap('start')&remap('target')
    assert common=={(1,3)}
    sides={(a,a+1) for a in range(7)}|{(0,7)}
    def midpoint(a,b):
        return tuple((x+y)*.5 for x,y in zip(a,b))
    def show(center,method,j,title):
        edges=remap('start')|sides
        for r in tr[method][1:j+1]:
            edges.remove(tuple(int(r[t]) for t in ('old_a','old_b')))
            edges.add(tuple(int(r[t]) for t in ('new_a','new_b')))
        assert common<=edges
        if j==len(tr[method])-1: assert edges==remap('target')|sides
        pts=[(center+(x-1176)*1.11,104+(y+25)*1.11) for x,y in xy]
        a=midpoint(pts[0],pts[7])
        b=midpoint(pts[0],pts[1])
        seen=0
        for face in combinations(range(8),3):
            if not set(combinations(face,2))<=edges:continue
            tri=[pts[k] for k in face]
            signs=[orient(a,b,q) for q in tri]
            touched=min(signs)<0<max(signs)
            seen+=int(touched)
            fc=('#fad4b9' if method=='shortest' and j==2 else ice) if touched else 'white'
            ax.add_patch(Polygon(tri,facecolor=fc,edgecolor=ink,lw=.55))
        assert seen==int(tr[method][j]['visits'].split()[0])
        for u,e in common: line(pts[u],pts[e],blue,1.9,z=3)
        line(pts[0],pts[7],ink,1.7,z=3)
        line(a,b,'white',2.1,z=5)
        line(a,b,rust,1.1,z=6)
        for x,y in [a,b]:ax.plot(x,y,'o',ms=2.8,mec='white',mew=.38,mfc=rust,zorder=7)
        label(center,140,title,size=8.2)
        label(center,68,str(seen)+' visits',color=rust if seen>4 else blue,bold=True)
    line((128,4),(128,160),grid,.7)
    label(281,155,'(b)  A terrain cavity with one common diagonal',bold=True)
    show(165,'shortest',0,'Initial')
    show(242,'shortest',2,'4 flips, step 2')
    show(319,'planned',3,'5 flips, step 3')
    show(397,'planned',5,'Target')
    line((136,58),(431,58),grid,.65)
    for j,t in enumerate(['Flip number','4-flip path','5-flip path']):
        y=47-20*j
        label(138,y,t,'left',size=8.05,bold=j==0)
        seq=range(6) if j==0 else [int(r['visits'].split()[0]) for r in tr[['shortest','planned'][j-1]]]
        for k,x in enumerate(seq):
            label(222+39*k,y,str(x),color=rust if (j==1 and x>4) else ink,bold=j==0 or (j==1 and x>4))
    line((136,37),(431,37),grid,.55)
    label(417,27,'–',color=grey)


if __name__=='__main__':
    walk()
    terrain()
    out=Path(sys.argv[1] if len(sys.argv)>1 else '.')
    out.mkdir(parents=True,exist_ok=True)
    fig.savefig(out/'fig6.pdf', metadata={'CreationDate':None, 'ModDate':None})
    plt.close(fig)
