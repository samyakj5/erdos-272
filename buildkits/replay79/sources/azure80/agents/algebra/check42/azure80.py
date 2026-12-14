"""Drop-in gates for reef80, spray80 or vine80 in the k=h=6, j=1 branch.

Uses gridcap unmodified. A successful cap is a certificate for a whole
lower region of (Z,E,Q), subject to the exact remaining budget.
"""
from stem80 import *
import stem80,gridcap
import spike80,cape80
cape80.wallet=spike80.sharp_wallet
from functools import lru_cache
from collections import defaultdict

# The row cap excludes the reserve. A result proved on a larger box is
# still an upper bound for all geometries on a smaller one.
covered=defaultdict(list)
@lru_cache(None)
def attempt(n,o,a,Z,E,Q):
    room=n*(n-1)//2+(n+3)//4
    rows=gridcap.cap(n,o,a,Z,E,Q,3,6,0,room)
    if rows is not None:
        covered[n,o,a].append((Z,E,Q,rows))
    return rows

def total(n,G,P,run=False,dbg=False):
    if G.lo!=G.hi or G.la!=G.ha or G.hi>3:return False
    o,a=G.lo,G.la
    if (n+1-o-a)%2 or not 0<=a<n-o:return False
    area=((n+1-o)**2-a*a)//4
    reserve=min(n+7,P)
    z,e,q=G.hz,G.he,min(G.hz+G.he,(G.D-o*(2*n+2-o)-a*a)//4)
    goal=n*(n-1)//2+(n+3)//4-area+G.lz+G.le-reserve
    if any(z<=Z and e<=E and q<=Q and rows<=goal for Z,E,Q,rows in covered[n,o,a]):
        return True
    if not run or G.hz!=G.lz or G.he!=G.le:return False
    if q<z+e:return False
    # Prefer reusing a nearby upper box. Very large coarse grids are avoided
    # until needed. The exact tuple and all original grains are retained.
    for grain in ((8,1,32,128) if o<=1 else (4,1,16,64)):
        up=lambda u:grain*((u+grain-1)//grain)
        rows=attempt(n,o,a,up(z),up(e),up(q))
        if dbg:print('TRACE',n,o,a,z,e,q,grain,rows,goal,flush=True)
        if rows is not None and rows<=goal:return True
    return False

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    assert B.N==B.M and 60<=B.N<=63 and B.K==B.U==B.H==B.V==6 and not B.pair and B.branch==1
    q=(G.minimum(B.N)+B.budget4())//4
    if G.hi<=3 and total(B.N,G,gain(B)):
        return (q,0,'trace')
    base=stem80.gates(B,G,limit,level,refined,dbg,early)
    if G.hi<=3 and base[0]>q and total(B.N,G,gain(B),True,dbg):
        return (q,0,'trace')
    return base
