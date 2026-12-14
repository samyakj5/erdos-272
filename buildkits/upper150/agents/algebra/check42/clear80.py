"""Two prices, one slot count, and the missing-interval test.  Exact n, k and h."""
from pathlib import Path
from functools import cache
from math import comb
import sys
here=Path(__file__).resolve().parent
alg=here.parent
vault=alg.parent.parent/'independent'/'next279'/'vault'/'algebra'
structure=alg.parent/'structure'
sys.path[:0]=list(map(str,(vault,alg,structure)))
import step16 as imports
from lower import Geometry,INF
import march,verify_lower as verifier,dart2,flank,field,mosaic,inside14,tilt,seated,chainpair
from corrtest import gain
from twin import shortgain
from toll import charged as star
from small_center import ceilroot
panel=inside14
def short_board():
    global panel
    sys.path.insert(0,str(structure))
    import band102,speed70
    speed70.install()
    band102.reach=speed70.fast
    panel=band102

@cache
def rates(n,K,t):
    extra=chainpair.direct(n,t,K,10)
    a=tuple(min(star(n,t,r),r*(n-2)-comb(r,2)+extra[r]) for r in range(11))
    assert a[0]==0 and min(y-x for x,y in zip(a,a[1:]))>12
    return a

@cache
def envelope(B,t):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    through=h>k
    R=rates(n,L,t); F=rates(n,max(h,L),t)
    if B.branch==1:
        P=gain(B)
        rows=[(k-2,k,j,0) for j in range(1,k-2)]
        rows.extend((k-1,k,j,P-1)for j in range(1,k-1))
        rows.extend((k-1,k-1,j,shortgain(B))for j in range(2,k-1))
        rows.extend((k,k,j,P)for j in range(2,k-1))
    else:
        rows=[(k,k,k-1 if B.pair else 1,0)]
    # The first common hit is paid separately.
    def off(u,v,j,credit):
        w=k-int(through)
        a=u-j;b=v-j
        def tails(a,b):
            return a*F[b]-b*(a*j+comb(a,2))
        return (j-1)*F[w]-w*comb(j,2)+min(tails(a,b),tails(b,a))-t*credit
    O=max(off(*r)for r in rows)
    # All partner lists away from the first root have anterior exclusions ≤ k−1.
    bonus=min(R[h]-R[h-1],min(F[r]-F[r-1]-(k-1) for r in range(1,k+1)))
    return R[h],O,bonus

def central(X):
    n=X.B.N;mid=X.mid;G=X.G
    a=min(X.A,X.T)-mid
    if a<=0 or a*a<=G.hz or 2*mid>=n:return INF
    u=min(2*(G.hz//a),2*a-ceilroot(4*(a*a-G.hz)))
    return mosaic.exact(G.hi+u,2*mid)

def one(X,L,H,hmin=0):
    n=X.B.N;G=X.G
    A=max(0,((n+1)**2-G.D)//4)
    return panel.chargegrid(n,L-1,H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,0,INF,False,hmin)
def price(B,G,L,allow):
    n=B.N
    if n>=80:return flank.stepcosts(B,G,L,allow)
    X=Geometry(B,G)
    R=max(0,min(X.A,X.T)-X.mid)
    lo,T=flank.base(n,B.K,B.H,L,tuple(allow))
    return [0,0]+[flank.bound(n,B.K,B.H,L,d,G.hi,G.hz,R,lo,T)for d in range(2,(n-1)//(L-1)+1)]

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    q=(B.budget4()+G.minimum(n))//4
    if G.lo==G.hi and G.la==G.ha and G.hi<n and (n-G.hi+1-G.ha)%2:return q,0,'parity'
    goal=max(q,(B.budget4()+G.D-max(2,(G.D-G.minimum(n))//8))//4)
    X=Geometry(B,G,2)
    C=central(X)
    old=(INF,'')
    W=0
    for t in (1,2):
        if t>1:W=one(X,L,h)
        R,O,b=envelope(B,t)
        pct=(R+O-max(0,b-C)+W)//t
        old=min(old,(pct,'reserve'))
        if old[0]<=goal:return *old[:1],t,old[1]
        raw=field.raysweep(X,t)
        old=min(old,((raw+W)//t,'field'))
        if dbg:print(t,'one',W,'first',pct,'field',(raw+W)//t)
        if old[0]<=goal:return old[0],t,old[1]
    if h>k:
        U=imports.Improved(n,n,k,k,h,h,True)
        Y=Geometry(U,G,2)
        near=one(Y,h,h)
        R,O,_=envelope(B,2)
        R1,O1,_=envelope(B,1)
        A=max(0,((n+1)**2-G.D)//4)
        rw=seated.rootplus(n,n,L-1,h,A,G.hi,G.hz,n-G.lo,min(X.A,X.T))
        r=min(R1,(R+rw)//2)
        u=min(O1,(O+near)//2,tilt.pocket(U,G,2,[near],G.hi,True))
        old=min(old,(r+u,'mixed'))
        if dbg:print('miss',h,near,'root',r,'away',u,'adjusted',old)
        if old[0]<=goal:return old[0],2,old[1]
    Q=tilt.pocket(B,G,2,[W],G.hi)
    old=min(old,(Q,'holes'))
    if old[0]<=goal:return old[0],2,old[1]
    best=old[0]
    for ell in sorted({L,max(L,h)}):
        extra=dart2.loss(n,L,h) if ell>L else 0
        held=[]
        for i in range(9):
            target=goal+extra+sum(held)
            full=price(B,G,ell,[target,2*target-W+1])
            if held:full=[max(a,b) for a,b in zip(full,held)]
            if held==full:break
            held=full
            best=min(best,old[0]-extra-sum(full))
            if best<=goal:return goal,ell,'deficit'
        if dbg:print('held',ell,held,extra,best,goal,q)
    return best,0,'plain'
