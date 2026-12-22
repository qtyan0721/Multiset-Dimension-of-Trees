"""Finite subcubic trees. Returns a resolving set or None for the unique
infinite family. Uses bounded search over the spare slots at the centre.
The input is a nonempty adjacency list for a tree on 0,...,n-1."""
from binary import build, fork, levels, horizontal, stats, rooted
from collections import deque,Counter
from functools import lru_cache
from itertools import combinations,product
import sys

def distances(G,x):
    D=[-1]*len(G); D[x]=0; q=deque([x])
    while q:
        u=q.popleft()
        for v in G[u]:
            if D[v]<0:
                D[v]=D[u]+1; q.append(v)
    return D

def diam(G):
    a=max(range(len(G)),key=distances(G,0).__getitem__)
    d=distances(G,a)
    v=max(range(len(G)),key=d.__getitem__)
    p=[v]
    while v!=a:
        v=next(x for x in G[v] if d[x]==d[v]-1)
        p.append(v)
    return p

def verify(G,W):
    """Independent of the rooting and of the congruences. BFS from every mark."""
    assert W is not None and set(W)<=set(range(len(G)))
    assert len(W)<=len(G)-len(diam(G))+2
    records=[[] for _ in G]
    for w in W:
        for s,t in zip(records,distances(G,w)):s.append(t)
    assert len({tuple(sorted(s)) for s in records})==len(G),(G,W)

def pair(A,B,save=False):
    W=fork(A,B,()).marks
    extra=W-A.marks-B.marks
    if save and len(extra)==3:
        return A.marks|B.marks|{min(extra),A.root}
    return W

def change(A,F):
    """Variants differing from the default at the last consumed level.
    Lower slots are free except for the possible repair of the child roots."""
    if A.f!=F or not A.consumed: return
    X,Y=A.kids
    pool=X.slots(F+1)[:3]+Y.slots(F+1)[:3]
    for k in range(4):
        for subset in combinations(pool,k):
            W=X.marks|Y.marks|set(subset)
            if (len(W)-len(A.marks))%4!=2:continue
            if not horizontal(A.nodes,W):W.add(X.root)
            if horizontal(A.nodes,W):yield W

def triples(arms,r,n):
    W=set.union(*(z.marks for z in arms))
    nodes=set.union(*(z.nodes for z in arms))
    F=max(z.f for z in arms)
    cap=n-2*r+1
    if F==1:
        assert all(z.perfect for z in arms)
        return None
    def good(U):
        return len(U)<=cap and horizontal(nodes,U)
    # Try a binary join and use a small number of bits on the isolated arm.
    for i,A in enumerate(arms):
        B,C=(z for z in arms if z is not A)
        P=pair(B,C)
        for j in {1,2,F,A.f}:
            slots=A.slots(j)
            for k in range(min(2,len(slots))+1):
                Q=P|A.marks|set(slots[:k])
                if good(Q):return Q
                if good(Q|{A.root}):return Q|{A.root}
        for D in change(A,F):
            Q=P|D
            if good(Q):stats['central shift']+=1;return Q
            if good(Q|{A.root}):stats['central shift']+=1;return Q|{A.root}
    # Bounded search. For each arm all slots at depth 2 are kept; one or
    # two arbitrary slots at the other depths suffice. Match by direct distance.
    stats['central search']+=1
    slots=[]
    for A in arms:
        for j in sorted({1,2,F,F-1,F-2}):
            slots+=A.slots(j)[:2 if j in (2,F) else 1]
    for k in range(min(8,cap-len(W))+1):
        for U in combinations(slots,k):
            if good(W|set(U)):return W|set(U)
    raise AssertionError((arms,r,n))

def solve(G):
    assert G and all(len(t)<=3 for t in G)
    path=diam(G);D=len(path)-1;r=D//2
    if D+1==len(G):return {path[0]}
    if D==2:return None
    V={}
    def orient(v,p,u):
        V[u]=v
        return tuple(orient(x,v,u+(i,)) for i,x in enumerate(z for z in G[v] if z!=p))
    if D%2:
        l,h=path[r:r+2]
        A=build(orient(l,h,(0,)),(0,));B=build(orient(h,l,(1,)),(1,))
        W=set()
        for T in [A,B]:W.update(T.marks or {max(T.nodes,key=len)})
        if len(W)%2==0:W.add(A.root)
    else:
        c=path[r]
        t=orient(c,-1,())
        arms=[build(x,(i,)) for i,x in enumerate(t)]
        full=[A for A in arms if A.height==r and A.marks]
        thin=[A for A in arms if A.height==r and not A.marks]
        W=set().union(*(A.marks for A in arms if A.height<r))
        if len(full)>=2:
            layers=Counter(a.count(r) for a in full)
            if len(full)==3 and len(layers)==1:
                W=triples(full,r,len(G))
                if W is None:return None
            else:
                for k in layers:
                    group=[a for a in full if a.count(r)==k]
                    W.update(group[0].marks if len(group)==1 else pair(*group,save=True))
        elif full:
            A=full[0];W.update(A.marks)
            tip=max(thin[0].nodes,key=len)
            W.add(tip)
            if A.count(r)==1 and A.count(r-1)==0:W.add(tip[:-1])
        else:
            u,v=(max(a.nodes,key=len) for a in thin[:2])
            W.update((u,v,v[:-1]))
    return {V[x] for x in W}

def graph(t):
    G=[[]]
    def rec(u,t):
        for b in t:
            v=len(G);G.append([u]);G[u].append(v);rec(v,b)
    rec(0,t)
    return G

def check_family(G):
    # In the excluded family all internal degrees are 3 and all leaves
    # are at distance r from the unique centre. Test this independently.
    path=diam(G);D=len(path)-1
    if D%2 or D==0:return False
    d=distances(G,path[D//2])
    return all(len(G[i])==(1 if x==D//2 else 3) for i,x in enumerate(d))

def test(G):
    W=solve(G)
    assert (W is None)==check_family(G)
    if W is not None:verify(G,W)
    return W

@lru_cache(None)
def height(t):
    return 1+max((height(x) for x in t),default=-1)

def all_shapes(n):
    # Even diameter: unordered branches at the unique centre.
    # Odd diameter: unordered halves of equal height.
    for i in range(1,n//2+1):
        j=n-i
        for x in rooted(i):
            for y in rooted(j):
                if i==j and y<x:continue
                if height(x)!=height(y):continue
                yield graph(x+(y,))
    for i in range(1,(n-1)//2+1):
        for j in range(i,n-i):
            k=n-1-i-j
            if k and k<j:continue
            for x in rooted(i):
                for y in rooted(j):
                    if i==j and y<x:continue
                    if not k:
                        if height(x)==height(y):yield graph((x,y))
                    else:
                        for z in rooted(k):
                            if j==k and z<y:continue
                            h=sorted(map(height,(x,y,z)))
                            if h[1]==h[2]:yield graph((x,y,z))

def unrooted(nmax):
    test([[]]);total=1;excluded=0
    for n in range(2,nmax+1):
        for G in all_shapes(n):
            excluded+=int(test(G) is None);total+=1
        print('unrooted through',n,total,'infinite',excluded,dict(stats),flush=True)

if __name__=='__main__':unrooted(int(sys.argv[1]) if len(sys.argv)>1 else 15)
