"""Separate the position of c at the common hull pivot; extend clear80."""
from clear80 import *
import clear80 as Base
@cache
def visible(n,o,z,d,u,gap):
    if min(d,u)<1 or d*u<=z:return INF
    a,b=sorted((d,u))
    q=z//a if z<=a*(b-a)else a+b-ceilroot(4*(a*b-z))
    return mosaic.exact(o+q,min(n-1,gap))
@cache
def room(n,h,L,r):
    A=[0,0]
    for step in range(2,(n-1)//(L-1)+1):
        g=1+(n-1)//step
        m=(r+step-1)//step
        A.append(sum(min(s,g+1-s)-max(0,min(s-m,g+1-s))for s in range(L,min(g+1,h))))
    return tuple(A)
@cache
def by_depth(n,h,L,o,z,a,u,r):
    # radius r from p downwards. Both c and the nearest partner are covered if possible.
    D=a-r
    R0=visible(n,o,z,D,a-u,r+u)
    caps=[INF]*min(h,o)
    for i in range(1,h-len(caps)+1):
        W=(i+1)//2
        caps.append(visible(n,o,z,D,W,n-D-W+1))
    # The omitted width and maximum gap are nonincreasing in W.
    out=[]
    for t in (1,2):
        F=rates(n,L,t)
        val=F[h]
        pay=0
        for m in range(1,h+1):
            pay+=(min(caps[-1],R0)if m==1 else caps[-m])
            val=min(val,F[h-m]-m*(h-m)+pay)
        out.append(val)
    return tuple(out)
def central_bounds(B,G,old,W,charges,off1,off2,other,rootcharge,goal,dbg=False):
    # Use upper bound on distance in the visible costs, lower bound in the deficits.
    n=B.N;k=B.K;h=B.H;L=B.lower()
    X=Geometry(B,G,2)
    a=min(X.A,X.T)
    r0=X.mid
    assert h>k
    def loss(r):
        floor=room(n,h,L,r)
        return sum(map(max,floor,charges))
    def bound(r):
        f1,f2=by_depth(n,h,L,G.hi,G.hz,a,r0,r)
        rmax=min(f1,(f2+rootcharge)//2)
        return min(old,f1+off1,(f2+W+off2)//2,rmax+other)
    lo=0
    while True:
        maxD=loss(lo)
        if old-maxD<=goal:return goal
        if bound(lo)-maxD>goal:
            if dbg:print('radius open',lo,maxD,bound(lo),old,goal)
            return old-sum(charges)
        hi=n
        while lo+1<hi:
            mid=(lo+hi)//2
            if bound(mid)-maxD<=goal:lo=mid
            else:hi=mid
        if hi==n:return goal
        lo=hi

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if B.H==B.K:return Base.gates(B,G,limit,level,refined,dbg,early)
    n=B.N;k=B.K;h=B.H;L=B.lower()
    q=(B.budget4()+G.minimum(n))//4
    if G.lo==G.hi and G.la==G.ha and G.hi<n and (n-G.hi+1-G.ha)%2:return q,0,'parity'
    goal=max(q,(B.budget4()+G.D-max(2,(G.D-G.minimum(n))//8))//4)
    X=Geometry(B,G,2)
    C=central(X)
    old=(INF,'');W=0
    for t in (1,2):
        if t>1:W=one(X,L,h)
        R,O,b=envelope(B,t)
        pct=(R+O-max(0,b-C)+W)//t
        old=min(old,(pct,'reserve'))
        if old[0]<=goal:return old[0],t,old[1]
        raw=field.raysweep(X,t)
        old=min(old,((raw+W)//t,'field'))
        if dbg:print(t,'one',W,'first',pct,'field',(raw+W)//t)
        if old[0]<=goal:return old[0],t,old[1]
    U=imports.Improved(n,n,k,k,h,h,True)
    Y=Geometry(U,G,2)
    near=one(Y,h,h)
    R,O,b2=envelope(B,2)
    R1,O1,b1=envelope(B,1)
    A=max(0,((n+1)**2-G.D)//4)
    rw=seated.rootplus(n,n,L-1,h,A,G.hi,G.hz,n-G.lo,min(X.A,X.T))
    r=min(R1,(R+rw)//2)
    u=min(O1,(O+near)//2,tilt.pocket(U,G,2,[near],G.hi,True))
    old=min(old,(r+u,'mixed'),((2*R1+O+near-max(0,min(b1,b2)-C))//2,'mix'))
    if dbg:print('miss',h,near,'root',r,'away',u,'adjusted',old)
    if old[0]<=goal:return old[0],2,old[1]
    Q=tilt.pocket(B,G,2,[W],G.hi)
    old=min(old,(Q,'holes'))
    if old[0]<=goal:return old[0],2,old[1]
    best=old[0]
    for ell in [L]:
        extra=0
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
    val=central_bounds(B,G,old[0],W,held,O1,O,u,rw,goal,dbg)
    return min(best,val),0,'located'
