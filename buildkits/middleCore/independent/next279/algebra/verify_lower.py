"""Branch-and-bound certificate for lower.py. Run in a single process."""
from lower import *
from collections import Counter
from time import perf_counter

def split_box(G,N,M,spare):
    # Parameter weights estimate the impact of each interval on a count.
    # They affect only speed, never the validity of the enclosure.
    dims=[
        (G.hi-G.lo,'lo','hi'),
        ((G.hz-G.lz)*2/M,'lz','hz'),
        ((G.he-G.le)*2/M,'le','he'),
        ((G.ha**2-G.la**2)/(3*M),'la','ha')]
    _,l,h=max(dims)
    x,y=getattr(G,l),getattr(G,h)
    if x>=y:return []
    mid=(x+y)//2
    if l=='la':mid=min(y-1,isqrt((x*x+y*y)//2))
    return [replace(G,**{h:mid}),replace(G,**{l:mid+1})]

def prove(B,limit=8,dbg=False,maxboxes=15000,level=2,refined=True):
    spare=B.budget4();N=B.N;M=B.M
    stats=Counter()
    if B.cost(1)*4<=spare:return (stats,None)
    pending=[Geo((M+1)**2)]
    while pending:
        G=pending.pop().tighten(N,M)
        if G is None:continue
        stats['boxes']+=1
        need=G.minimum(N)
        allowed=(need+spare)//4
        # A quick non-geometric attempt when the geometry is unconstrained.
        coarse=(G.lo+G.lz+G.le+G.la==0 and G.hi==M and G.D>(M*M)//3)
        bound=estimate(B,G,limit,0 if coarse else level,refined=refined,early=allowed)
        req=4*bound[0]-spare
        if req<=need:
            stats[bound[2]]+=1;continue
        if dbg and stats['boxes']<40:print(' ',G,'need',need,'req',req,bound)
        if req<=G.D-max(1,(G.D-need)//30):
            stats['descent']+=1
            pending.append(replace(G,D=req-1));continue
        if coarse:
            bound=estimate(B,G,limit,level,refined=refined,early=allowed)
            req=4*bound[0]-spare
            if req<=need:
                stats[bound[2]]+=1;continue
            if req<=G.D-max(1,(G.D-need)//30):
                stats['descent']+=1
                pending.append(replace(G,D=req-1));continue
        new=split_box(G,N,M,spare)
        if not new or stats['boxes']>=maxboxes:
            return stats,(G,req,bound)
        if req<=G.D:new=[replace(g,D=req-1) for g in new]
        stats['split']+=1
        pending.extend(new)
    return stats,None

def hbands(N,M,K,U):
    z=2*M//25
    U=min(U,z)
    if K>U:return
    V=min(z,max(2*U,M//25))
    yield Band(N,M,K,U,K,V)
    for y in [min(z,3*M//50),z]:
        if y>V:
            yield Band(N,M,K,U,V+1,y,True)
            V=y

def trial(N,M,ks=None,dbg=False,level=2,refined=True,maxboxes=15000):
    c=Counter();st=perf_counter();fails=[];worst=(-1,)
    if ks is None:ks=range(2,2*M//25+1)
    for a in ks:
        k,u=a if type(a)==tuple else (a,a)
        for B in hbands(N,M,k,u):
            stats,fail=prove(B,dbg=dbg,level=level,refined=refined,maxboxes=maxboxes)
            if stats['boxes']>worst[0]:worst=(stats['boxes'],B)
            if fail:fails.append((B,fail))
            c+=stats
            if fail or dbg:
                print(B,stats,fail,round(perf_counter()-st,2),flush=True)
    print(N,M,c,worst,len(fails),'failures',round(perf_counter()-st,2),flush=True)
    return c,fails

if __name__=='__main__':
 import sys
 args=list(map(int,sys.argv[1:]))
 if len(args)<2:args=[800,800]
 trial(*args[:2],ks=args[2:] or None)
