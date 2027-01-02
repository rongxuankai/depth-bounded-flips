"""Reference construction for ordered full binary trees.
Python 3.10+, standard library. Shapes are nested pairs with consecutive
integer leaves beginning at any nonnegative integer. The existence theorem
and the independent replay verifier are in the accompanying Lean development. The Python
implementation favors readability and materializes all intermediate states.
"""
from functools import lru_cache
from collections import deque
import preorder as P

def leaf(t):
    return isinstance(t,int)

@lru_cache(maxsize=60000)
def depths(t):
    if leaf(t):
        return (0,)
    return tuple(x+1 for x in depths(t[0])+depths(t[1]))

def height(t):
    return max(depths(t))

def size(t):
    return len(depths(t))

def order(t):
    if leaf(t):
        return (t,)
    return order(t[0])+order(t[1])

def show(t):
    if leaf(t):
        return chr(97+t) if t<26 else 'x'+str(t)
    return '('+show(t[0])+show(t[1])+')'

def balanced(n,start=0):
    assert n>0
    if n==1:return start
    return balanced(n//2,start),balanced(n-n//2,start+n//2)

def rotations(t):
    """All legal single associativity moves, regardless of depth."""
    if leaf(t):
        return
    a,b=t
    if not leaf(a):yield a[0],(a[1],b)
    if not leaf(b):yield (a,b[0]),b[1]
    for x in rotations(a):yield x,b
    for y in rotations(b):yield a,y

def expose(t,i):
    """Raise gap i to the root, emitting every intermediate tree, endpoints included."""
    assert 0<i<size(t)
    a,b=t;k=size(a)
    if i==k:return [t]
    if i<k:
        out=[(v,b) for v in expose(a,i)]
        (l,r),_=out[-1]
        out.append((l,(r,b)))
    else:
        out=[(a,v) for v in expose(b,i-k)]
        _,(l,r)=out[-1]
        out.append(((a,l),r))
    return out

def close_last(u,x):
    """Move x from the root to the final singleton of u, pairing the two."""
    if leaf(u):return [(u,x)]
    l,r=u
    return [(u,x)]+[(l,v) for v in close_last(r,x)]

def halve(s):
    """Return the pairing walk and its contracted endpoint.

    Retain the first label in each pair, plus any unmatched final label.
    Pairs are never split in the lifted recursive walk. A call may see
    nonconsecutive labels at later levels, but their order is unchanged.
    """
    if leaf(s):return [s],s
    l,r=s
    left,a=halve(l)
    path=[(v,r) for v in left]
    u=left[-1]
    if size(l)%2:
        if leaf(r):
            # Closing the last singleton absorbs the entire right child.
            path.extend(close_last(u,r)[1:])
            return path,a
        raised=expose(r,1)
        path.extend((u,v) for v in raised[1:])
        x,r=raised[-1]
        # The first new state is a root rotation, the rest close the pair.
        closed=close_last(u,x)
        path.extend((v,r) for v in closed)
        u=closed[-1]
    right,b=halve(r)
    path.extend((u,v) for v in right[1:])
    return path,(a,b)

def bridge(s,t):
    """At most 8 max(0,n-2) rotations at cap max(height(s),height(t))+1.

    This is a global height guarantee. Individual leaf depths need not
    stay within one level of their corresponding endpoint maxima.
    """
    labels=order(s)
    assert labels==order(t)
    if s==t:return [s]
    n=len(labels)
    left,a=halve(s)
    right,b=halve(t)
    blocks={labels[i]:(labels[i],labels[i+1]) for i in range(0,n-1,2)}
    if n%2:blocks[labels[-1]]=labels[-1]
    def expand(v):
        if leaf(v):return blocks[v]
        return expand(v[0]),expand(v[1])
    middle=[expand(v) for v in bridge(a,b)]
    out=concat(left,middle,right[::-1])
    assert len(out)-1<=8*(n-2)
    return out

def shortest(s,t,caps):
    """Breadth-first search for caps at most three."""
    back={s:None}; todo=deque([s])
    while todo:
        u=todo.popleft()
        if u==t:
            out=[]
            while u is not None:
                out.append(u); u=back[u]
            return out[::-1],len(back)
        for v in rotations(u):
            if v not in back and all(d<=b for d,b in zip(depths(v),caps)):
                back[v]=u
                todo.append(v)
    return None,len(back)


from typing import NamedTuple
class Node(NamedTuple):
    n:int
    key:tuple
    light:bool
    l:object=None
    r:object=None

def single(h):
    if h<0:raise ValueError("height bound is too small")
    return Node(1,('F',1),h>=1)

def join(a,b,h):
    if h<1:raise ValueError("height bound is too small")
    n=a.n+b.n
    light=(n-1).bit_length()<h
    tag=('F',n)
    if h<=3:
        if h==3 and n==6 and a.n==3:tag=('six',3)
        if h==3 and n==7:tag=('seven',a.n)
        return Node(n,tag,light,a,b)
    if not a.light and not b.light:
        return Node(n,('D',a.key,b.key),False,a,b)
    if n==2:return Node(n,tag,True,a,b)
    q=1<<min(h-4,n.bit_length())
    # Choose the right child for shortening when possible. Only sizes matter.
    if b.light and a.n>1:
        x,y,z=a.l.n,a.r,b.n
    else:
        assert a.light and b.n>1
        x,y,z=a.n,b.l,b.r.n
    if not y.light:
        if min(x,z)>2*q:return Node(n,('T',x,y.key,z),False,a,b)
        if x<=2*q:
            x+=y.l.n
            mid=y.r.n
        else:
            z+=y.r.n
            mid=y.l.n
    else:mid=y.n
    if min(x,z)>3*q and mid>q:
        return Node(n,('U',x,mid,z),False,a,b)
    assert n<=9*q
    return Node(n,tag,light,a,b)

def classify(t,h):
    """Explicit stack, a constant number of operations at each node."""
    todo=[(t,h)];done=[]
    while todo:
        u,d=todo.pop()
        if u is None:
            b=done.pop();a=done.pop()
            done.append(join(a,b,d))
        elif isinstance(u,int):done.append(single(d))
        else:
            if d<=0:raise ValueError("height bound is too small")
            todo.extend([(None,d),(u[1],d-1),(u[0],d-1)])
    return done[0]

def key(t,h):
    return classify(t,h).key

def shape_data(t):
    labels=[];H=0
    todo=[(t,0)]
    while todo:
        u,d=todo.pop()
        if isinstance(u,int):
            labels.append(u)
            H=max(H,d)
        else:todo.extend([(u[1],d+1),(u[0],d+1)])
    return labels,H

def same_label(a,b):
    # D branches have disjoint subtrees. No expansion of a shared subexpression.
    todo=[(a,b)]
    while todo:
        v,w=todo.pop()
        if type(v)!=type(w):return False
        if isinstance(v,tuple):
            if len(v)!=len(w):return False
            todo.extend(zip(v,w))
        elif v!=w:return False
    return True

def reachable(s,t,h):
    a,x=shape_data(s);b,y=shape_data(t)
    if a!=b or max(x,y)>h:return False
    if h>=len(a)-1:return True
    return same_label(key(s,h),key(t,h))

def minimum_peak(s,t):
    a,x=shape_data(s);b,y=shape_data(t)
    if a!=b:raise ValueError("leaf order differs")
    h=max(x,y)
    if h>=len(a)-1:return h
    return h+int(not same_label(key(s,h),key(t,h)))


def concat(*paths):
    out=[]
    for path in paths:
        assert path
        if out:
            assert out[-1]==path[0],(out[-1],path[0])
            out.extend(path[1:])
        else:out.extend(path)
    return out

def pair(L,R):
    return [(a,R[0]) for a in L]+[(L[-1],b) for b in R[1:]]

def free(s,t,mid=None):
    """Reshape outer blocks at depth one. The middle has its own subpath."""
    (a,b),c=s
    (l,m),r=t
    if mid is None:mid=bridge(b,m)
    assert mid[0]==b and mid[-1]==m
    if a==l:
        return pair(pair([a],mid),bridge(c,r))
    return concat([s,(a,(b,c))],pair(bridge(a,l),pair(mid,[c])),
                  [(l,(m,c)),((l,m),c)],pair([(l,m)],bridge(c,r)))

def split(s):
    (a,b),c=s
    return size(a),size(b),size(c)
def canon(i,x,y,z):
    return ((balanced(x,i),balanced(y,i+x)),balanced(z,i+x+y))
def first(t):
    while not leaf(t):t=t[0]
    return t

def pack(s,q):
    """Merge the left pair without changing the opposite block."""
    x,y,_=split(s);i=first(s);right=s[1]
    assert x+y<=4*q and y<=2*q
    if x<=2*q:
        a,b=s[0]
        if height(a)<=q.bit_length():return [s]
        return free(s,((balanced(x,i),b),right))
    M=balanced(2*q,i)
    rem=balanced(x+y-2*q,i+2*q)
    cut=expose(rem,x-2*q)
    a,b=cut[-1]
    part=[((M,a),b)]+[(M,t) for t in cut[::-1]]
    path=concat(free(s,(part[0],right)),pair(part,[right]))
    assert len(path)-1<=9*(4*q)-2
    return path

def shuttle(A,B,C,E):
    """Three rotations inside the active child."""
    return [((A,(B,C)),E),(A,((B,C),E)),(A,(B,(C,E))),((A,B),(C,E))]

def saturate(s,q):
    """Fill X to 4q leaves, leaving a short middle and keeping Z fixed."""
    x,y,_=split(s);i=first(s);Z=s[1]
    assert x<=4*q and y<=2*q and x+y>4*q and (x<=3*q or y<=q)
    A=balanced(2*q,i)
    if y<=q:
        D=balanced(x-2*q,i+2*q)
        E=balanced(y,i+x)
        ready=free(s,(((A,D),E),Z))
    else:
        U=balanced(x-2*q,i+2*q)
        W=balanced(y-q,i+x)
        E=balanced(q,i+x+y-q)
        D=(U,W)
        back=pair(shuttle(A,U,W,E)[::-1],[Z])
        ready=concat(free(s,back[0]),back)
    # Raise the outside block so D can be changed at depth two.
    B=balanced(q,i+2*q)
    C=balanced(size(D)-q,i+3*q)
    change=pair(pair([A],bridge(D,(B,C))),[(E,Z)])
    F=balanced(q,i+3*q)
    G=balanced(x+y-4*q,i+4*q)
    exchange=concat(shuttle(A,B,C,E),
                    pair([(A,B)],bridge((C,E),(F,G))),
                    shuttle(A,B,F,G)[::-1])
    path=ready+change+pair(exchange,[Z])
    assert len(ready)-1<=10*(4*q) and len(path)-1<=18*(4*q)
    return path

def mirror(t):
    top=first(t)*2+size(t)-1
    def go(u):
        if leaf(u):return top-u
        return go(u[1]),go(u[0])
    return go(t)

def turn_right(s):
    (a,b),c=s
    return a,(b,c)

def turn_left(s):
    a,(b,c)=s
    return (a,b),c

def fill_left(s,q):
    """Merge if possible. Otherwise fill the left side and switch sides."""
    x,y,z=split(s)
    if x+y<=4*q:return pack(s,q)
    path=saturate(s,q)
    other=mirror(turn_right(path[-1]))
    finish=pack if x+y+z<=8*q else saturate
    path.extend(mirror(t) for t in finish(other,q))
    if x+y+z>8*q:path.append(turn_left(path[-1]))
    return path

def fill(s,q):
    """Lower the tree or fill both outside blocks, starting on a movable side."""
    x,y,z=split(s)
    if x<=3*q or y<=q:
        path=fill_left(s,q)
    else:
        assert z<=3*q
        path=[s]+[mirror(t) for t in fill_left(mirror(turn_right(s)),q)]
        if x+y+z>8*q:path.append(turn_left(path[-1]))
    if x+y+z<=8*q:
        assert height(path[-1])<=q.bit_length()+2 and len(path)-1<=27*(4*q)
    else:
        assert split(path[-1])==(4*q,x+y+z-8*q,4*q) and len(path)-1<=37*(4*q)
    return path

def grid(s,t,q):
    if s==t:return [s]
    p,r=fill(s,q),fill(t,q)
    # Above half capacity the two perfect outside blocks already agree.
    meet=bridge if size(s)<=8*q else free
    path=concat(p,meet(p[-1],r[-1]),r[::-1])
    assert len(path)-1<=76*(4*q)
    return path

def small(s,t,h):
    assert h<=3
    seq,_=shortest(s,t,[h]*size(s))
    assert seq and len(seq)<=11
    return seq

def trim(s,h):
    """Lower a light tree, charging a heavy child for the final merge."""
    if height(s)<h:return [s]
    n=size(s)
    if h<=3:return small(s,balanced(n,first(s)),h)
    root=classify(s,h)
    assert root.light and n>=3
    if root.l.light and root.r.light:
        path=pair(trim(s[0],h-1),trim(s[1],h-1))
    else:
        p=normal(s,h)
        path=concat(p,fill(p[-1],1<<(h-4)))
    assert len(path)-1<=min(143*n,48*(1<<h)) and height(path[-1])<h
    return path

def normal(s,h):
    if size(s)<=2:return [s]
    l,r=s
    q=1<<(h-4)
    L=classify(l,h-1);R=classify(r,h-1)
    if not (L.light or R.light):return [s]
    if R.light and not leaf(l):
        path=pair([l],trim(r,h-1))
    else:
        path=pair(trim(l,h-1),[r])
        a,(b,c)=path[-1];path.append(((a,b),c))
    (a,b),c=path[-1]
    x,y,z=split(path[-1])
    if classify(b,h-2).light:
        path=concat(path,pair(pair([a],trim(b,h-2)),[c]))
    elif min(x,z)>2*q:
        return path
    elif x<=2*q:
        a1=balanced(x,first(a))
        path=concat(path,free(path[-1],((a1,b),c)))
        u,v=b
        path.append((((a1,u),v),c))
    else:
        c1=balanced(z,first(c))
        path=concat(path,free(path[-1],((a,b),c1)))
        u,v=b
        path.extend([(a,(b,c1)),(a,(u,(v,c1))),((a,u),(v,c1))])
    core=path[-1]
    return concat(path,free(core,canon(first(s),*split(core))))

def local(s,t,h):
    if s==t:return [s]
    if h<=3:return small(s,t,h)
    if max(height(s),height(t))<h:return bridge(s,t)
    root=classify(s,h)
    if root.light:
        p=trim(s,h);r=trim(t,h)
        return concat(p,bridge(p[-1],r[-1]),r[::-1])
    tag=root.key[0]
    if tag=='D':return pair(local(s[0],t[0],h-1),local(s[1],t[1],h-1))
    p=normal(s,h);r=normal(t,h)
    a,b=p[-1],r[-1]
    if tag=='F':meet=grid(a,b,1<<(h-4))
    elif tag=='T':meet=free(a,b,local(a[0][1],b[0][1],h-2))
    else:
        assert tag=='U' and a==b
        meet=[a]
    return concat(p,meet,r[::-1])

def budget(n,h=None):
    """Uniform size bound, also using the vacancy bound when a cap is supplied."""
    assert n>=1
    if h is None or h>=n.bit_length()+2:return 294*n
    return min(294*n,232*((1<<h)-n))

def construct(s,t,h=None):
    """Return a route at the specified cap, or at the minimum peak if omitted.
    A disconnected or illegal pair at a supplied cap gives None.
    """
    n=size(s); seq=order(s)
    if order(t)!=seq or seq!=tuple(range(first(s),first(s)+n)):
        raise ValueError('Use identically ordered consecutive integer leaf labels.')
    if h is None:h=minimum_peak(s,t)
    if not reachable(s,t,h):return None
    h=min(h,n-1)
    out=local(s,t,h)
    assert out[0]==s and out[-1]==t and len(out)-1<=budget(n,h)
    assert max(map(height,out))<=h
    return out

def encode(path):
    """Zero-based indices in exactly the order of Tight.Replay.options."""
    codes = []
    for a, b in zip(path, path[1:]):
        if shape_data(a)[0] != shape_data(b)[0]:
            raise ValueError('non-rotation in trace')
        goal = P.pack(b)
        j = next((i for i, x in enumerate(P.turns(P.pack(a))) if x == goal), None)
        if j is None:
            raise ValueError('non-rotation in trace')
        codes.append(j)
    return codes


def replay(a, b, h, codes):
    if shape_data(a)[0] != shape_data(b)[0]:
        return False
    state = P.pack(a)
    if not P.fits(state, h):
        return False
    for j in codes:
        if not isinstance(j, int) or j < 0:
            return False
        state = next((x for i, x in enumerate(P.turns(state)) if i == j), None)
        if state is None or not P.fits(state, h):
            return False
    return state == P.pack(b)


def parse(s):
    """Single letters or dots stand for leaves. Whitespace is ignored."""
    stack, names = [], []
    for ch in ''.join(s.split()):
        if ch == '(':
            stack.append(None)
        elif ch == ')':
            if (len(stack) < 3 or stack[-3] is not None or
                    stack[-2] is None or stack[-1] is None):
                raise ValueError('expected exactly two children')
            right, left = stack.pop(), stack.pop()
            stack[-1] = (left, right)
        elif ch.isalpha() or ch == '.':
            stack.append(len(names))
            names.append(ch)
        else:
            raise ValueError('expected a parenthesis, letter or dot')
    if len(stack) != 1 or stack[0] is None:
        raise ValueError('expected one complete tree')
    return stack[0], names


def erase_loops(path):
    loc={};out=[]
    for u in path:
        if u not in loc:
            loc[u]=len(out);out.append(u)
        else:
            while out[-1]!=u:del loc[out.pop()]
    return out

def simplify(path,h):
    """An optional shortening pass. Every new segment is checked for height.
    The proof uses the unsimplified route; this pass never increases length.
    """
    if not path:return path
    base=erase_loops(path)
    def compact(p):
        a,b=p[0],p[-1]
        if len(p)<=2:return p
        if b in rotations(a):return [a,b]
        d=bridge(a,b)
        if len(d)<=len(p) and all(height(t)<=h for t in d):return d
        if len(p)<=5:return p
        cut=len(p)//2
        return concat(compact(p[:cut+1]),compact(p[cut:]))
    result=base
    for _ in range(2):
        result=erase_loops(compact(result))
        result=erase_loops(compact(result[::-1]))[::-1]
    assert len(result)<=len(path) and result[0]==path[0] and result[-1]==path[-1]
    return result

if __name__=='__main__':
    import argparse
    cli=argparse.ArgumentParser(description='Height-bounded binary tree rotations')
    cli.add_argument('source',nargs='?',default='(a((bc)(de)))')
    cli.add_argument('target',nargs='?',default='((ab)(c(de)))')
    cli.add_argument('--cap',type=int,default=None)
    cli.add_argument('--raw',action='store_true',help='skip optional shortening')
    args=cli.parse_args()
    a,na=parse(args.source);b,nb=parse(args.target)
    if na!=nb:cli.error('different leaf sequences')
    def draw(t):return na[t] if leaf(t) else '('+draw(t[0])+draw(t[1])+')'
    h=minimum_peak(a,b) if args.cap is None else args.cap
    p=construct(a,b,h)
    if p is None:print('No path under cap',h)
    else:
        if not args.raw:p=simplify(p,h)
        ids=encode(p)
        if not replay(a,b,h,ids):raise RuntimeError('verification failed')
        print('cap',h,'moves',len(ids),'codes',ids)
        for j,t in enumerate(p):print(j,draw(t),'height',height(t))
