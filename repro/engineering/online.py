"""In-place flip guard, for strictly convex patches in boundary order.

A call to try_flip either commits one admissible exchange or leaves the
guard unchanged. Users supply a valid initial triangulation and maintain
a fixed entry, static per-exit budgets and fixed boundary.
"""
from study import levels, pp, plan, whole


class RangeMax:
    def __init__(self,values):
        self.n=len(values)
        self.maximum=[0]*(4*self.n)
        self.lazy=[0]*(4*self.n)
        def build(p,a,b):
            if a+1==b:
                self.maximum[p]=values[a]
                return
            c=(a+b)//2
            build(2*p,a,c)
            build(2*p+1,c,b)
            self.maximum[p]=max(self.maximum[2*p:2*p+2])
        build(1,0,self.n)

    def add(self,l,r,z):
        def change(p,a,b):
            if l<=a and b<=r:
                self.maximum[p]+=z
                self.lazy[p]+=z
                return
            c=(a+b)//2
            if l<c: change(2*p,a,c)
            if r>c: change(2*p+1,c,b)
            self.maximum[p]=self.lazy[p]+max(self.maximum[2*p],self.maximum[2*p+1])
        change(1,0,self.n)

    @property
    def peak(self):return self.maximum[1]


class Guard:
    """Assumes valid convex triangulation and positive integer visit budgets."""
    def __init__(self,start,locked,budgets):
        n=self.n=len(budgets)
        self.current=set(start)
        self.locked=frozenset(locked)
        if n<2 or len(self.current)!=n-2 or not self.locked <= self.current:
            raise ValueError('Inconsistent triangulation or locked edges')
        if any(not 0<=a<b<=n or b-a==1 or (a,b)==(0,n) for a,b in self.current):
            raise ValueError('Invalid diagonal')
        if any(type(d)!=int or d<1 for d in budgets):
            raise ValueError('Invalid budgets')
        self.index=RangeMax([d-h for d,h in zip(levels(self.current,n),budgets)])
        if self.index.peak>0: raise ValueError('Starting state exceeds budgets')

    def try_flip(self,old,new):
        if old not in self.current or old in self.locked or new in self.current:
            return False
        a,b,c,d=sorted(old+new)
        if not 0<=a<b<c<d<=self.n or {old,new}!={(a,c),(b,d)}:
            return False
        for x,y in [(a,b),(b,c),(c,d),(a,d)]:
            if y-x>1 and (x,y)!=(0,self.n) and (x,y) not in self.current:
                return False
        sign=1 if old==(a,c) else -1
        self.index.add(a,b,-sign)
        self.index.add(c,d,sign)
        if self.index.peak>0:
            self.index.add(a,b,sign)
            self.index.add(c,d,-sign)
            return False
        self.current.remove(old)
        self.current.add(new)
        return True


def compile_plan(s,t,exterior=None):
    """Return locked edges, inside budgets and a checked exchange list.

    Omit exterior for individual endpoint budgets. Give one fixed exterior
    cost per exit for simultaneous patch and whole-query peak budgets.
    """
    u,v=pp.diagonals(s),pp.diagonals(t)
    n=len(pp.leaves(s))
    locks=u&v
    caps=[max(x,y) for x,y in zip(levels(u,n),levels(v,n))]
    b=max(caps)
    if exterior is None:
        w=[b-x for x in caps]
    else:
        if len(exterior)!=n or any(type(x)!=int or x<0 for x in exterior):
            raise ValueError('Expected one nonnegative exterior cost per exit')
        w=whole.both_weights(s,t,exterior)
    peak=max(pp.cost(s,w),pp.cost(t,w))
    budgets=[peak+1-x for x in w]
    moves=plan(s,t,locks,w)[0]
    guard=Guard(u,locks,budgets)
    for m in moves:
        if not guard.try_flip(*m):raise RuntimeError('Invalid plan')
    if guard.current!=v: raise RuntimeError('Target mismatch')
    return locks,budgets,moves


if __name__=='__main__':
    s=(((0,1),2),(3,4))
    t=((0,1),(2,(3,4)))
    print(compile_plan(s,t))
