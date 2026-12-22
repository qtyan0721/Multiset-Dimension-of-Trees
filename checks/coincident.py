"""The F=4 overlap in Section 5.2. Construct two explicit triples and
check the two possible differences of parities needed at depth two."""
from binary import build,horizontal
from subcubic import graph,verify
from stress import perfect

def reg(need_equal):
    # X has one free slot at depth 4. The short side has a forced 1 there.
    pair=perfect(1)
    x=((pair,),)
    short=(pair,)
    a=(x,)
    b=(x,short) if need_equal else (x,)
    t=(a,b,a)
    arms=[build(z,(i,)) for i,z in enumerate(t)]
    for u in arms:
        assert u.height==5 and u.f==4 and len(u.slots(4))==1
        assert u.count(5)==1 and u.ep==0
    W=set()
    for i,u in enumerate(arms):
        W.update(u.marks)
        if u.count(4)%2 != int(i==2):
            W.add(u.slots(4)[0])
    # The even difference needs 0 versus 2. For odd use 0 versus 1.
    W.update(arms[1].slots(2))
    def walk(z,path=()):
        yield path
        for i,s in enumerate(z):yield from walk(s,path+(i,))
    ids={u:i for i,u in enumerate(walk(t))}
    assert horizontal(set(ids),W)
    G=graph(t)
    verify(G,{ids[w] for w in W})
    counts=[[sum(y in W and len(y)==j for y in u.nodes) for j in (2,4)] for u in arms]
    print('order',len(G),'(depth 2,depth 4) per arm',counts,'marks',len(W))
if __name__=='__main__':
    reg(True)
    reg(False)
