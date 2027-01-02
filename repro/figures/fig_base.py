"""Draw Fig. 4 from an independent enumeration of the 42 heptagon triangulations.

Usage: python3 fig_base.py [destination]
Only Matplotlib and the Python standard library are required.
"""
from pathlib import Path
from itertools import combinations
from math import cos, sin, pi
import sys
import matplotlib as mpl
mpl.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.patches import Polygon, Rectangle

N = 7
# In the left-to-right order of the two endpoints in Fig. 1.
# ((ab)((cd)(ef))) and ((a(bc))(d(ef))) respectively.
S = [(0,2,6), (0,1,2), (2,4,6), (2,3,4), (4,5,6)]
T = [(0,3,6), (0,1,3), (1,2,3), (3,4,6), (4,5,6)]


def crossing(e,f):
    i,j=e
    k,l=f
    return i<k<j<l or k<i<l<j


def exact_profile():
    ds = [(i,j) for i,j in combinations(range(N),2) if 1 < j-i < N-1]
    def extract(faces):
        return frozenset(e for f in faces for e in combinations(f,2) if e in ds)
    a,b = extract(S), extract(T)
    ts = [frozenset(z) for z in combinations(ds,N-3)
          if all(not crossing(e,f) for e,f in combinations(z,2))]
    assert len(ts)==42 and a in ts and b in ts
    adj = {z:[v for v in ts if len(v^z)==2] for z in ts}

    def depth(z,base):
        # Count triangles along every base-to-side segment.
        def same_chain(d,e,f):
            i,j=d
            return (i<=e<j)==(i<=f<j)
        return max(1+sum(not same_chain(d,base,f) for d in z)
                   for f in range(N) if f!=base)

    def feasible(h):
        seen={a}
        work=[a]
        for z in work:
            for v in adj[z]:
                if heights[v]<=h and v not in seen:
                    seen.add(v)
                    work.append(v)
        return b in seen

    out=[]
    for base in range(N):
        heights = {z:depth(z,base) for z in ts}
        g = max(heights[a],heights[b])
        p = next(h for h in range(g,N-1) if feasible(h))
        out.append((heights[a],heights[b],g,p))
    return out


def draw(dest):
    data = exact_profile()
    dS,dT,lower,peaks = zip(*data)
    assert dS == (4,4,4,4,4,4,3) and dT == (4,5,5,4,5,5,3)
    assert peaks == (4,5,5,4,5,5,4)
    assert lower == (4,5,5,4,5,5,3)
    optimal = {i for i,p in enumerate(peaks) if p==min(peaks)}
    exceptional = {i for i,p in enumerate(peaks) if p>lower[i]}
    ink, cold, warm = '#1b2b40','#225175','#983e13'
    def accent(i):
        return warm if i in exceptional else cold if i in optimal else ink
    mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':8,'pdf.fonttype':42})
    width,height = 464,120
    fig=plt.figure(figsize=(width/72,height/72))
    ax=fig.add_axes([0,0,1,1],aspect='equal',xlim=(0,width),ylim=(0,height))
    ax.axis('off')
    def text(x,y,s,clr=ink,ha='center',bold=False,sz=8):
        ax.text(x,y,s,ha=ha,va='center',color=clr,size=sz,
                weight='bold' if bold else 'normal')
    def line(x,y,u,v,c,w,dashed=False):
        ax.plot([x,u],[y,v],color=c,lw=w,solid_capstyle='round',linestyle=(0,(1.6,1.05)) if dashed else '-')
    def mesh(X,faces,tag):
        Y,R=66,38
        pts=[(X+R*cos(-pi/2-(2*i+1)*pi/N),
              Y+R*sin(-pi/2-(2*i+1)*pi/N)) for i in range(N)]
        for f in faces:
            ax.add_patch(Polygon([pts[i] for i in f],closed=True,
                                  facecolor='#eef5fa',edgecolor=ink,lw=.8))
        ax.add_patch(Polygon(pts,closed=True,fill=False,edgecolor=ink,lw=1.05))
        for i in sorted(optimal):
            a, b = pts[i], pts[(i+1)%N]
            if i in exceptional:
                line(*a,*b,'white',1.6)
            line(*a,*b,accent(i),2.9,i in exceptional)
        for i,(x,y) in enumerate(pts):
            text(X+1.17*(x-X),Y+1.17*(y-Y),str(i),sz=7.5)
        ax.text(X,10.3,tag,color=ink,ha='center',va='center',style='italic',size=9)
    mesh(49,S,'S')
    mesh(145,T,'T')
    x0, pitch = 267,27.6
    for i in sorted(optimal):
        ax.add_patch(Rectangle((x0+pitch*i,30),pitch,81,
                     facecolor=('#ffead7' if i in exceptional else '#e0eef7'),
                     edgecolor='none'))
    for y,w in ((111,.85),(94,.55),(47,.4),(30,.85)):
        line(198,y,x0+pitch*N,y,ink,w)
    for y,label in zip((102.5,86,70.5,55,38.5),
                       ('Entry side','Depth of S','Depth of T','Endpoint max.','Min. peak')):
        text(200,y,label,ha='left',bold=y in (102.5,38.5),sz=7.8)
    for i,(s,t,lo,p) in enumerate(data):
        x=x0+pitch*(i+.5)
        text(x,102.5,f'[{i},{i+1}]' if i+1<N else '[0,6]',accent(i),bold=i in optimal,sz=7.2)
        for y,num in zip((86,70.5,55),(s,t,lo)):
            text(x,y,str(num),warm if (i in exceptional and y==55) else ink)
        text(x,38.5,str(p),accent(i),bold=True,sz=8.3)
        if i in exceptional:
            line(x-4.5,32.9,x+4.5,32.9,warm,.85)
    line(199,12,212,12,cold,2.7)
    text(217,12,'Optimal, no increase',cold,ha='left',sz=7.6)
    line(325,12,341,12,warm,2.7,True)
    text(345,12,'Optimal, one extra level',warm,ha='left',sz=7.6)
    dest.mkdir(exist_ok=True,parents=True)
    fig.savefig(dest/'fig4.pdf',metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)
    print('PASS: endpoints match Fig. 1 and peaks agree with heptagon BFS.')


if __name__=='__main__':
    draw(Path(sys.argv[1] if len(sys.argv)>1 else '.'))
