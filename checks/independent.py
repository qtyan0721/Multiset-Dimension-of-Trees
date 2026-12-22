"""An independent count of the nonisomorphic shapes checked in the logs.
P = planted rooted binary trees. R = vertex-rooted subcubic trees.
T = R + unordered pairs(P) - ordered pairs(P), by dissymmetry.
Numbers are derived without constructing any of the tree shapes."""
from pathlib import Path
import re

def prod(A,B):
    return [sum(A[j]*B[i-j] for j in range(i+1)) for i in range(len(A))]
def sub(A,k):
    return [A[i//k] if i%k==0 else 0 for i in range(len(A))]

def check(n):
    P=[0]*(n+1)
    for k in range(1,n+1):
        P[k]=int(k==1)+P[k-1]+(prod(P,P)[k-1]+sub(P,2)[k-1])//2
    p2=prod(P,P);p3=prod(P,p2)
    r=prod(P,sub(P,2))
    U2=[(x+y)//2 for x,y in zip(p2,sub(P,2))]
    U3=[(x+3*y+2*z)//6 for x,y,z in zip(p3,r,sub(P,3))]
    R=[0]+[P[i]+U3[i-1] for i in range(1,n+1)]
    T=[r+u-a for r,u,a in zip(R,U2,p2)]
    for k in range(1,n+1):
        print(k,P[k],T[k],sum(P[:k+1]),sum(T[:k+1]))
    for name,A in [('binary',P),('whole',T)]:
        lines=Path(name+'.log').read_text().splitlines()
        for x in lines:
            k,a=map(int,re.search('through ([0-9]+) ([0-9]+)',x).groups())
            assert a==sum(A[:k+1])
    print('All counts agree.')
if __name__=='__main__':check(20)
