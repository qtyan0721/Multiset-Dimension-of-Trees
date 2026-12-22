"""Construct horizontal resolvers of rooted binary trees. Python >= 3.10.
A rooted tree is a tuple of child trees. A leaf is (). Vertices are named
by addresses, the root () and the i-th child of u named u+(i,)."""
from collections import Counter, defaultdict
from itertools import combinations, product
from dataclasses import dataclass
from functools import lru_cache

stats=Counter()

def levels(nodes):
    D=defaultdict(list)
    for x in sorted(nodes): D[len(x)].append(x)
    return D

@dataclass
class Result:
    root:tuple
    f:int
    marks:set
    free:set
    nodes:set
    ep:int
    height:int  # absolute final depth
    perfect:bool
    consumed:bool=False
    kids:tuple=()

    def count(self,j):
        return sum(len(u)==j for u in self.marks)

    def slots(self,j):
        return sorted(u for u in self.free if len(u)==j)

def fork(a,b,u,audit=True):
    H=max(a.height,b.height)
    F=max(a.f,b.f)
    def gap(j): return a.count(j)-b.count(j)
    skip=any(gap(j) % 2**(j-F) or (j>=H-1 and gap(j))
             for j in range(F+1,H+1))
    g=F if skip else F-1
    ep=a.count(g+2)%2
    W=a.marks|b.marks
    Z=a.free|b.free|{u}
    if not skip:
        parity=1^(a.ep if a.f==F else 0)^(b.ep if b.f==F else 0)
        q=(parity-gap(F))%2
        sa,sb=a.slots(F),b.slots(F)
        if parity==0: stats['epsilon mismatch']+=1
        use=max((sa,sb),key=len)
        # In the parity-even case equality at the two child roots must
        # also be prevented. A single extra mark must go to the right side.
        if not parity and all(gap(j)==0 for j in range(F+1,H+1)):
            if gap(F)==0:
                q=2
            if abs(gap(F))==1:
                stats['one apart']+=1
                use=sa if gap(F)>0 else sb
                if not use:
                    q=3
                    use=sb if gap(F)>0 else sa
        if q>=2:stats['double' if q==2 else 'triple']+=1
        assert q<=len(use),(a,b,F,q)
        assert any(gap(j) for j in range(F+1,H+1)) or gap(F)+(q if use is sa else -q)!=0
        W.update(use[:q])
        Z.difference_update(sa+sb)
    perfect=a.perfect and b.perfect and a.height==b.height
    return Result(u,g,W,Z,a.nodes|b.nodes|{u},ep,H,perfect,not skip,(a,b))

def build(t,u=(),audit=True):
    c=tuple(build(x,u+(i,),audit) for i,x in enumerate(t))
    if len(c)==0:
        return Result(u,len(u),set(),{u},{u},0,len(u),True)
    if len(c)==1:
        a=c[0]
        return Result(u,a.f,a.marks.copy(),a.free|{u},a.nodes|{u},0,a.height,False,False,c)
    assert len(c)==2
    b=fork(*c,u,audit)
    if audit: check(b)
    return b

def check(b):
    assert b.free.isdisjoint(b.marks) and b.root in b.free
    assert b.perfect==(b.f==len(b.root))
    assert set(levels(b.free))==set(range(len(b.root),b.f+1))
    assert all(b.count(j)%2**(j-b.f-1)==0 for j in range(b.f+1,b.height+1))
    assert all(c.f<=b.f+1 for c in b.kids)
    if b.f==len(b.root)+1: assert b.count(b.f+1)<=2
    if b.ep:
        assert len(b.kids)==2 and all(c.f==b.f+1 for c in b.kids)
    if len(b.nodes)>b.height-len(b.root)+1:
        assert b.count(b.height)>0
        assert len(b.marks)<=len(b.nodes)-(b.height-len(b.root))-1

def d(x,y):
    # common prefix
    k=0
    while k<min(len(x),len(y)) and x[k]==y[k]: k+=1
    return len(x)+len(y)-2*k

def horizontal(nodes,marks):
    return len({(len(x),tuple(sorted(d(x,y) for y in marks))) for x in nodes})==len(nodes)

def rooted(n):
    return _rooted(n)

@lru_cache(None)
def _rooted(n):
    if n==1:return ((),)
    return tuple((s,) for s in rooted(n-1))+tuple(
        (x,y) for i in range(1,(n-1)//2+1) for x in rooted(i)
        for y in rooted(n-1-i) if i<n-1-i or x<=y)

def exhaustive(nmax,allfree=9):
    total=assigns=0
    for n in range(1,nmax+1):
        for t in rooted(n):
            b=build(t)
            check(b)
            if n<=allfree:
                z=list(b.free)
                for m in range(1<<len(z)):
                    assert horizontal(b.nodes,b.marks|{x for i,x in enumerate(z) if m>>i&1})
                    assigns+=1
            else:
                assert horizontal(b.nodes,b.marks)
            total+=1
        print('rooted through',n,total,'all free assignments through',min(n,allfree),assigns,dict(stats),flush=True)

if __name__=='__main__':
    import sys
    exhaustive(int(sys.argv[1]) if len(sys.argv)>1 else 14)
