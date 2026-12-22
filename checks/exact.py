"""Construct the exact solutions in sections 8 and 9. The upper tree is a
nested tuple. A terminal parent is represented by its number of arms.
All terminal parents are at one depth. Here the common end tree is perfect.
No graph algorithms from the marking construction are used to verify it."""
from subcubic import verify,diam
from itertools import combinations
from collections import Counter

def dimensions(t,d=0):
    if isinstance(t,int):
        assert t>=2
        return d,t,t,1
    hs=[dimensions(u,d+1) for u in t]
    a=hs[0][0]
    assert all(h[0]==a for h in hs)
    return a,max(len(t),*(h[1] for h in hs)),sum(h[2] for h in hs),sum(h[3] for h in hs)

def construct(t,h):
    assert h>=1 and (isinstance(t,int) or len(t)>=2)
    a,K,A,P=dimensions(t)
    J=[1+(i%2)+2*(a+1)*(i//2) for i in range(K+1)]
    L=2*a+max(J)
    T=tuple(range(K+1))
    def assign(t):
        if isinstance(t,int):
            return [tuple([None]+list(range(t-1)))], [t-1]
        tags=[]; sizes=[]; seen=set();tot=Counter()
        for i,u in enumerate(t):
            rows,ks=assign(u)
            cnt=Counter(j for row in rows for j in row if j is not None)
            # For each distinct value moved to coordinate zero, arrange
            # the remaining coordinates canonically, then rotate the whole
            # histogram. Or use a distinguished coordinate with a unique
            # rank block. The sorted, nonconstant word has K+1 rotations.
            order=sorted(T,key=lambda x:cnt[x])
            assert cnt[order[0]]!=cnt[order[-1]]
            for r in T:
                perm={j:(w+r)%(K+1) for w,j in enumerate(order)}
                new=Counter({perm[j]:cnt[j] for j in T})
                sig=tuple(new[j] for j in T)
                if sig in seen:continue
                if i==len(t)-1 and len({tot[j]+new[j] for j in T})==1:continue
                seen.add(sig);tot.update(new)
                tags.extend(tuple(perm.get(j) for j in row) for row in rows)
                sizes.extend(ks);break
            else:raise AssertionError
        return tags,sizes
    labels=iter(assign(t)[0])
    G=[[]];W=set()
    def edge(u):
        v=len(G);G.append([u]);G[u].append(v);return v
    def core(u,b):
        if b==0:return
        v=edge(u);w=edge(u)
        W.add(v)
        core(v,b-1);core(w,b-1)
    def rec(u,s):
        if isinstance(s,int):
            row=next(labels)
            assert len(row)==s
            for j in row:
                v=u
                for q in range(1,L+1):
                    v=edge(v)
                    if j is not None and J[j]==q:W.add(v)
                core(v,h)
        else:
            for x in s:rec(edge(u),x)
    rec(0,t)
    assert len(W)==A*2**h-P
    assert len(diam(G))==2*(a+L+h)+1
    verify(G,W)
    return (a,K,A,P,L,h,len(G),len(W))

if __name__=='__main__':
    print('depth K arms terminal_parents L h n md')
    for s,h in [(2,6),(2,1),(6,3),((2,3,4),2),(((2,4),(5,),(3,2,2)),3),
                (((3,)*3,)*3,2),(((3,)*3,)*3,3),
                ((((2,3),(3,)),((2,2),(2,2,2))),2),
                (((4,)*4,)*4,2)]:
        print(*construct(s,h),flush=True)

def short_star(k,L,h):
    # All possible words, in increasing order of weight.
    assert 2<=k<=2**L and h>=1
    W=set();G=[[]]
    def edge(u):
        v=len(G);G.append([u]);G[u].append(v);return v
    def core(u,h):
        if h:
            v=edge(u);w=edge(u);W.add(v)
            core(v,h-1);core(w,h-1)
    words=[s for j in range(L+1) for s in combinations(range(1,L+1),j)][:k]
    for s in words:
        v=0
        for i in range(1,L+1):
            v=edge(v)
            if i in s:W.add(v)
        core(v,h)
    verify(G,W)
    assert len(W)==k*(2**h-1)+sum(map(len,words))
    return len(G),len(W)

if __name__=='__main__':
    total=0
    for L in range(1,6):
        for k in range(2,2**L+1):
            for h in range(1,4):
                short_star(k,L,h)
                total+=1
    print('short stars',total)
    print('k=8 L=3 h=2',*short_star(8,3,2))
