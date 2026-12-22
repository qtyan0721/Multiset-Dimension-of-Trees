"""Small independent minimum check. Enumerate all sets until first success.
Uses an adjacency construction separate from the theorem's generator and
Floyd-Warshall distances. Python standard library only."""
from itertools import combinations
from math import comb

def tree(k,L,h):
    edges=[]
    def new(u):
        edges.append((u,len(edges)+1))
        return len(edges)
    for _ in range(k):
        v=0
        for _ in range(L):v=new(v)
        layer=[v]
        for _ in range(h):
            layer=[new(u) for u in layer for _ in range(2)]
    n=len(edges)+1
    d=[[0 if x==y else n for y in range(n)] for x in range(n)]
    for u,v in edges:d[u][v]=d[v][u]=1
    for z in range(n):
        for x in range(n):
            for y in range(n):d[x][y]=min(d[x][y],d[x][z]+d[z][y])
    return d

def minimum(d):
    n=len(d)
    col=[[ (n+1)**e for e in row] for row in d]
    def distinct(S):
        seen=set()
        for row in col:
            v=sum(row[i] for i in S)
            if v in seen:return False
            seen.add(v)
        return True
    for j in range(n+1):
        for S in combinations(range(n),j):
            if distinct(S):return len(S)
    return None

def formula(k,L,h):
    if k>2**L:return None
    a=k*(2**h-1)
    for j in range(1+L):
        q=min(comb(L,j),k);a+=j*q;k-=q
    return a

if __name__=='__main__':
    count=0
    for h in (1,2):
        for L in range(1,6):
            for k in range(2,6):
                d=tree(k,L,h)
                if len(d)>17:continue
                m=minimum(d)
                assert m==formula(k,L,h)
                print('k L h n md',k,L,h,len(d),m)
                count+=1
    print('all',count,'agree')
