"""Plug-in for exact or boxed arm geometries, n=60..63, k=6, first alternative.
A successful trial bounds the WHOLE family without any prior price credits.
The original proof is used whenever the trace estimate is too coarse.
"""
from strata80 import *
import strata80,gridcap
from functools import lru_cache
@lru_cache(40000)
def direct(n,o,a,z,e,Q,skipped,goal):
    if goal<skipped:return None
    if 0<=o<=3 and 0<=a<n-o and (n+1-o-a)%2==0:
        return gridcap.cap(n,o,a,z,e,Q,3,6,skipped,goal)
    return None

def total(n,G,P,dbg=False):
    bound=n*(n-1)//2+(n+3)//4
    if G.lo!=G.hi or G.la!=G.ha or G.hi>3:return False
    if G.hi>=2 and (G.lz!=G.hz or G.le!=G.he):return False
    o,a=G.lo,G.la
    if (n+1-o-a)%2 or not 0<=a<n-o:return False
    area=((n+1-o)**2-a*a)//4
    # Empty interval union is impossible when o<=3.
    Z,E,Q=G.hz,G.he,min(G.hz+G.he,(G.D-o*(2*n+2-o)-a*a)//4)
    S=area-G.lz-G.le
    if S<=0:return False
    reserve=min(n+7,P)
    # First try an enlarged box, permitting reuse in adjacent boxes.
    for grain in ((64,16,1)if o<2 else (16,4,1)):
        if grain==1 and G.hz+G.he>G.lz+G.le:continue
        hi=lambda u:grain*((u+grain-1)//grain)
        lo=lambda u:grain*(u//grain)
        goal=bound-area+lo(G.lz+G.le)
        cap=direct(n,o,a,hi(Z),hi(E),hi(Q),reserve,goal)
        if dbg:print('GRID',n,o,a,Z,E,Q,'grain',grain,'reserve',reserve,'bound',cap,'goal',goal,'A<=',S)
        if cap is not None and cap+S<=bound:
            print('TRACECOVER',n,o,a,hi(Z),hi(E),hi(Q),reserve,goal,cap,flush=True)
            return True
    return False

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    assert B.N==B.M and 60<=B.N<=63 and B.K==B.U==6 and 6<B.H==B.V<=10 and not B.pair and B.branch==1
    q=(G.minimum(B.N)+B.budget4())//4
    base=strata80.gates(B,G,limit,level,refined,dbg,early)
    if base[0]>q and total(B.N,G,gain(B),dbg):
        return (q,0,'trace')
    return base
