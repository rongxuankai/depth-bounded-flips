"""Rebuild the comparison figures of flip paths from parenthesizations.
Usage: python draw.py [destination]. Only matplotlib is required.
The panels are exact combinatorial data with a regular polygon embedding.
"""
from pathlib import Path
from collections import Counter
import math,sys
import matplotlib as mpl
mpl.use('Agg')
from matplotlib import pyplot as plt
from matplotlib.patches import Polygon,FancyArrowPatch
mpl.rcParams.update({'font.family':'DejaVu Sans','font.size':8,'pdf.fonttype':42,'hatch.linewidth':0.43})
dest=Path(sys.argv[1] if len(sys.argv)>1 else '.')
dest.mkdir(exist_ok=True,parents=True)
ink='#1b2b40'
cold='#225175'
warm='#983e13'
fills=['#f8fafc','#d3e5f1','#9cbfd6','#ffdbb9']

def shape(word):
    stack=[]
    for token in word:
        if token=='(':stack.append(token)
        elif token==')':
            r=stack.pop();l=stack.pop()
            assert stack.pop()=='('
            stack.append((l,r))
        else:stack.append(token)
    assert len(stack)==1
    return stack[0]
def triangulate(word):
    triangles=[];letters=[]
    def visit(t,i,level):
        if type(t)==str:
            letters.append(t)
            return i+1
        k=visit(t[0],i,level+1);j=visit(t[1],k,level+1)
        triangles.append((i,k,j,level))
        return j
    n=visit(shape(word),0,1)
    assert letters==list('abcdefghijklmnopqrstuvwxyz'[:n])
    diags={(i,j) for i,k,j,d in triangles if d>1}
    assert len(diags)==n-2
    return n,triangles,diags
def validate(seq):
    info=[triangulate(w) for w in seq]
    for (_,_,a),(_,_,b) in zip(info,info[1:]):
        assert len(a^b)==2
        ((i,j),(k,l))=sorted(a^b)
        assert i<k<j<l
    return [max(t[-1] for t in tri) for n,tri,d in info]
def canvas(w,h,scale=1):
    fig=plt.figure(figsize=(6.45*scale,6.45*scale*h/w))
    ax=fig.add_axes([0,0,1,1],aspect='equal',xlim=(0,w),ylim=(0,h))
    ax.axis('off')
    return fig,ax
def tri(ax,word,x,y,r,labels=False,depth=True,areas=None):
    n,ts,es=triangulate(word)
    pts=[(x+r*math.cos(-math.pi/2-(2*i+1)*math.pi/(n+1)),y+r*math.sin(-math.pi/2-(2*i+1)*math.pi/(n+1))) for i in range(n+1)]
    for i,k,j,d in ts:
        xyz=[pts[i],pts[k],pts[j]]
        special=areas is not None
        face=(('#c5dfed' if any(i>=l and j<=l+3 for l in areas) else '#f2f4f6') if special else fills[d-1])
        ax.add_patch(Polygon(xyz,closed=True,facecolor=face,edgecolor=(warm if d==4 and not special else ink),lw=.58,hatch=('////' if d==4 and not special else None)))
        if depth:
            ax.text(*[sum(u)/3 for u in zip(*xyz)],str(d),color=ink,va='center',ha='center',size=7.1,fontweight='semibold',bbox=({'facecolor':face,'edgecolor':'none','pad':.4} if d==4 else None))
    for i,j in sorted(es):
        ax.plot(*zip(pts[i],pts[j]),color=(warm if areas is not None and j-i==2 else ink),lw=(1.35 if areas is not None and j-i==2 else .85),solid_capstyle='round')
    ax.add_patch(Polygon(pts,closed=True,fill=False,edgecolor=ink,lw=1.12))
    ax.plot(*zip(pts[0],pts[-1]),lw=2.7,color=ink,solid_capstyle='round')
    if labels:
        for i,(u,v) in enumerate(pts):
            ax.text(x+1.16*(u-x),y+1.16*(v-y),str(i),color=ink,size=7.5,ha='center',va='center')
def arrow(ax,x,y,u,v,alt=False,reverse=False):
    ax.add_patch(FancyArrowPatch((x,y),(u,v),arrowstyle='<|-|>' if reverse else '-|>',lw=1,mutation_scale=7.6 if reverse else 9,color=warm if alt else cold,shrinkA=0,shrinkB=0))
def save(fig,k):
    fig.savefig(dest/('fig'+str(k)+'.pdf'),metadata={'CreationDate':None,'ModDate':None})
    plt.close(fig)

a=['((ab)((cd)(ef)))','((ab)(c(d(ef))))','(((ab)c)(d(ef)))','((a(bc))(d(ef)))']
d=validate(a)
assert d==[3,4,3,3]
f,ax=canvas(12.1,3.19)
for i,w in enumerate(a):
    x=1.39+3.10*i
    tri(ax,w,x,1.80,1.03,True)
    ax.text(x,.20,'Depth '+str(d[i]),ha='center',va='center',color=warm if d[i]>3 else ink,fontsize=8.2,fontweight='bold' if i==1 else 'normal')
    if i<3:arrow(ax,x+1.31,1.8,x+1.79,1.8)
save(f,1)
p=['(a((bc)(de)))','((a(bc))(de))','(((ab)c)(de))','((ab)(c(de)))','((ab)((cd)e))','(((ab)(cd))e)']
q=[p[0],p[1],'(((a(bc))d)e)','((((ab)c)d)e)',p[-1]]
assert validate(p)==[3]*6 and validate(q)==[3,3,4,4,3]
f,ax=canvas(13.9,4.28)
for i,w in enumerate(p):
    x=.95+2.4*i
    tri(ax,w,x,3.1,.84,depth=False)
    if i<5:arrow(ax,x+.965,3.1,x+1.435,3.1,reverse=True)
for x,w in zip((5.75,10.55),q[2:4]):
    tri(ax,w,x,1.02,.84,depth=False)
arrow(ax,4.03,2.46,4.99,1.67,True,reverse=True)
arrow(ax,6.77,1.02,9.51,1.02,True,reverse=True)
arrow(ax,11.29,1.66,12.21,2.45,True,reverse=True)
ax.text(8.15,1.32,'Depth 4',size=8.4,color=warm,ha='center')
ax.text(.95,1.85,'S',size=9,color=ink,ha='center',fontstyle='italic')
ax.text(12.95,1.85,'T',size=9,color=ink,ha='center',fontstyle='italic')
save(f,2)
b=['(ab)c','(de)f','(gh)i','(jk)l']
c=['a(bc)','d(ef)','g(hi)','j(kl)']
def merge(t):return '((('+t[0]+')('+t[1]+'))(('+t[2]+')('+t[3]+')))'
seq=[merge(c[:i]+b[i:]) for i in range(5)]
assert validate(seq)==[4]*5
f,ax=canvas(10,4.05,.89)
for x,w in zip((2.3,7.7),(seq[0],seq[-1])):
    tri(ax,w,x,2,1.7,labels=True,depth=False,areas=(0,3,6,9))
arrow(ax,4.34,2,5.66,2)
ax.text(5,2.32,'4 flips',va='center',ha='center',fontsize=8,color=cold)
save(f,5)
print('Verified all consecutive diagonal exchanges, including the four disjoint changes.')
