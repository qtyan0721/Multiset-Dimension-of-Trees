from subcubic import graph,test
from binary import build,rooted,stats
import random
from collections import defaultdict

def perfect(h):
    return () if not h else (perfect(h-1),)*2

def random_tree(h,rate):
    if h==0:return ()
    x=random_tree(h-1,rate)
    q=rng.random()
    if q<0.25:return (x,)
    if q<0.45:return (x,x)
    y=random_tree(h-1 if q<rate else rng.randrange(h),rate)
    return x,y

rng=random.Random(190805879)
checks=0
def run(t):
    global checks
    checks+=1
    G=graph(t)
    try:return test(G)
    except Exception:
        print('failed',len(G),repr(t),flush=True);raise

if __name__=='__main__':
    for h in range(8):
        assert run((perfect(h),)*3) is None
    g=defaultdict(list)
    for n in range(3,12):
        for t in rooted(n):
            z=build(t)
            if not z.marks:continue
            g[z.height,z.count(z.height)].append(t)
            run((t,t,t))
    print('perfect and repeated',checks,stats,flush=True)
    for _ in range(2500):
        v=rng.choice(list(g.values()))
        run(tuple(rng.choices(v,k=3)))
    print('also equal height and final count',checks,stats,flush=True)
    for _ in range(650):
        h=rng.randint(2,7)
        x=random_tree(h,rng.random())
        k=rng.randrange(4)
        if k==0:run((x,)*3)
        elif k==1:run((x,x,random_tree(h,rng.random())))
        elif k==2:run(tuple(random_tree(h,rng.random()) for _ in range(3)))
        else:run(x+(random_tree(h,rng.random()),))
    print('also random',checks,stats,flush=True)
