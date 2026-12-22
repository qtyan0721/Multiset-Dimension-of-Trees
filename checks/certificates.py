"""Regression tests for the choice rules and for combinations of tall arms."""
from binary import build, horizontal, stats
from subcubic import graph,change,verify,test,pair
from stress import perfect
from ast import literal_eval
from pathlib import Path

def shortA():
    p=perfect(1)
    return ((perfect(2),), ((p,), (p,)))

def arm(i,h):
    t=perfect(i)
    for _ in range(h-i):t=(t,)
    return t

def check_change(t,expected):
    z=build(t,(0,))
    assert z.f==2 and z.consumed
    old=z.count(3)
    assert old==expected
    three=(t,)*3
    roots=[build(t,(i,)) for i in range(3)]
    a,b,c=roots
    v=list(change(a,2))
    assert v
    G=graph(three)
    def label(t,u=()):
        yield u
        for i,k in enumerate(t):yield from label(k,u+(i,))
    ids={u:i for i,u in enumerate(label(three))}
    for W in v:
        assert horizontal(a.nodes,W)
        assert abs(sum(len(x)==3 for x in W)-old)==2
        T=W|pair(b,c)
        if not horizontal(a.nodes|b.nodes|c.nodes,T):T.add(a.root)
        verify(G,{ids[x] for x in T})
    print('changed layer 3',old,'to',sorted({sum(len(x)==3 for x in w) for w in v}),
          'n',len(G),'solutions checked',len(v))

def case103():
    t=literal_eval(Path(__file__).with_name('case103.txt').read_text())
    G=graph(t)
    assert len(G)==103
    z=build(t[0],(0,))
    a,b=z.kids
    F=max(a.f,b.f)
    assert (a.count(F),b.count(F))==(0,1)
    wrong=a.marks|b.marks|{a.slots(F)[0]}
    assert not horizontal(z.nodes,wrong)
    assert horizontal(z.nodes,z.marks)
    W=test(G)
    print('n',len(G),'gap',a.count(F),b.count(F),'old choice fails, corrected size',len(W))

def high_degree():
    # The arbitrary-degree example of section 7 with no shorter side branches.
    for k in range(3,9):
        side=tuple(arm(i,k) for i in range(1,k+1))
        t=side+(side,)
        G=graph(t)
        def label(t,u=()):
            yield u
            for i,v in enumerate(t):yield from label(v,u+(i,))
        ids={u:i for i,u in enumerate(label(t))}
        W=set()
        for u in [(),(k,)]:
            for i,x in enumerate(side):W.update(build(x,u+(i,)).marks)
        if len(W)%2==0:W.add(())
        verify(G,{ids[x] for x in W})
        print('degree',k+1,'n',len(G),'marks',len(W))

if __name__=='__main__':
    case103()
    check_change(shortA(),2)
    p=(perfect(2),)
    check_change(((p,p),(p,p)),1)
    high_degree()
