from collections import Counter
from pathlib import Path
from functools import lru_cache
from time import monotonic
from dataclasses import replace
from math import isqrt
import sys
if not __debug__:raise RuntimeError
here=Path(__file__).resolve().parent
alg=here.parents[2]/'agents'/'algebra'/'check42'
sys.path[:0]=[str(here),str(alg)]
from low80 import target4,shortfirst
n,h,first,last=map(int,sys.argv[1].split(':'))
assert n==61 and h in (7,8) and 0<=first<=last<=n
sys.argv=['verify','--simple','--gap','--boost',*(['--side'] if sys.platform=='darwin' else [])]
import root61 as M
M.short_board()
assert M.silt61.__file__==str(here/'silt61.py')
if first<=8:
    import overlap61
    overlap61.install()
Geo=M.verifier.Geo
estimate=M.gates
class Direct(M.march.Slender):
    @lru_cache(10000)
    def budget4(self):
        assert self.N==self.M==n and self.K==self.U==6 and self.H==self.V==h and not self.through and self.branch==1 and not self.pair
        return target4(n,6,h,1,'delta')
B=Direct(n,n,6,6,h,h,False,1,False)
assert B.lower()==6 and M.gain(B)==shortfirst(n,6)
def exact(G,n):
    if G is None or G.lo!=G.hi:return G
    o=G.lo
    if o==n:
        if G.la<=1<=G.ha and G.le==G.lz==0:return replace(G,la=1,ha=1,he=0,hz=0).tighten(n,n)
        return None
    w=n-o
    if w<3:return None
    l=G.la+((w+1-G.la)%2)
    u=min(G.ha,w-1);u-=(w+1-u)%2
    if l>u:return None
    # The union covers each arm. Its one- and two-position cells are absent.
    e=max(G.le,2+int(u<w-1))
    zmax=((w-1)**2-l*l)//4
    # At least one interval. A gap opposite the pivot requires two.
    area=((w+1)**2-l*l)//4
    emax=area-G.lz-1-int(G.lz>0)
    if G.lz>zmax or e>emax:return None
    return replace(G,la=l,ha=u,le=e,he=min(emax,G.he),hz=min(G.hz,zmax)).tighten(n,n)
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
    pending=[Geo((M+1)**2,lo=first,hi=last)]
    while pending:
        G=exact(pending.pop().tighten(N,M),N)
        if G is None:continue
        stats['boxes']+=1
        if stats['boxes']%12000==0:print('TICK',n,h,first,last,stats['boxes'],round(monotonic()-start,2),G,flush=True)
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


start=monotonic()
s,r=prove(B,maxboxes=1600000)
if r is not None:
    print("MISS",n,h,first,last,s['boxes'],round(monotonic()-start,3),r)
    sys.exit(2)
print('PART',n,6,h,1,'north',first,last,s['boxes'],round(monotonic()-start,3),dict(s,checked4=B.budget4()))

