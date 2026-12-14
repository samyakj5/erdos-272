"""Combined root and off-root supply at thresholds one and two."""
from group80 import *
from array import array
from math import gcd
import ctypes
@lru_cache(11000)
def candidates(n,L,j,d,m):
    seq=[]
    for low,rem,items in flank.pre(n,L,j,d,m):
        I=array('i',items)
        for i in range(0,len(I),5):
            v=I[i+3]//d
            if d==6 and gcd(d,v)==1:continue
            I[i]=max(0,I[i]-flank.fee(n,d,v)-L+4)
        seq.append((low,rem,I))
    return seq
@lru_cache(300000)
def intervals(n,o,z,L,j,d,m):
    out=[]
    for low,rem,I in candidates(n,L,j,d,m):
        if 'speed70'in sys.modules:
            import speed70
            value=speed70.stairs(n,o,z,len(I)//5,rem,ctypes.cast(I.buffer_info()[0],speed70.IP))
        elif '--boost' in sys.argv:
            value=flank.kernel(n,o,z,len(I)//5,rem,I.buffer_info()[0])
        else:value=flank.reference(n,o,z,I,rem)
        assert value>=0
        if '--audit'in sys.argv:assert value==flank.reference(n,o,z,I,rem)
        out.append((low,value))
    return tuple(out)
@lru_cache(300000)
def hitcost(n,k,h,L,d,o,z,R,D,j,t):
    F=rates(n,L,t)
    full=F[h]+(j-1)*F[k]-k*comb(j,2)
    cap=visible(n,o,z,d*D+1-o,R,n-d*D-R)
    return full-max(0,F[h]-F[h-1]-cap)-sum(max(0,F[k]-F[k-1]-i-cap)for i in range(1,j))

@lru_cache(300000)
def step(n,k,h,L,d,o,z,R,low,allow):
    g=1+(n-1)//d
    best=flank.ar.erosion(g,L,k+1)
    for j,v in enumerate(low,1):
        e=flank.ar.erosion(g,L,j)
        if e>=best:break
        if e+v>=best:continue
        if d>9:best=e+v;continue
        lo=v;hi=min(best-e,125)
        while lo<hi:
            m=(lo+hi)//2
            possible=False
            for D,U in intervals(n,o,z,L,j,d,m):
                if all(U+hitcost(n,k,h,L,d,o,z,R,D,j,t)>a for t,a in enumerate(allow,1)):
                    possible=True;break
            if possible:hi=m
            else:lo=m+1
        best=min(best,e+lo)
    return best

def grid(B,G,L,allow):
    n=B.N;k=B.K;h=B.H
    X=Geometry(B,G)
    R=max(0,min(X.A,X.T)-X.mid)
    lo,_=flank.base(n,k,h,L,tuple(allow))
    return [0,0]+[step(n,k,h,L,d,G.hi,G.hz,R,lo,tuple(allow)) for d in range(2,(n-1)//(L-1)+1)]

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    q=(B.budget4()+G.minimum(n))//4
    if G.lo==G.hi and G.la==G.ha and G.hi<n and (n-G.hi+1-G.ha)%2:return q,0,'parity'
    goal=max(q,(B.budget4()+G.D-max(2,(G.D-G.minimum(n))//8))//4)
    X=Geometry(B,G,2)
    C=central(X)
    credit=[saving for _,saving in plans(B)]
    ps=range(len(credit))
    old=[(INF,'')]*len(credit)
    W=0
    def enter(p,v,why):
        old[p]=min(old[p],(v,why))
    def final():
        v,why=max(old)
        return v,0,why
    for t in (1,2):
        if t>1:W=one(X,L,h)
        for p in ps:
            R,O,b=envelope0(B,t,p)
            enter(p,(R+O-max(0,b-C)+W)//t,'reserve')
        if final()[0]<=goal:return final()
        raw=field.raysweep(X,t)
        for p in ps:enter(p,(raw+W)//t-credit[p],'field')
        if dbg:print(t,'one',W,'upper',old,goal,q)
        if final()[0]<=goal:return final()
    away=[]
    Z=W
    if h>k:
        Z=min(W,one(X,L,k,h))
        U=imports.Improved(n,n,k,k,h,h,True)
        Y=Geometry(U,G,2)
        near=one(Y,h,h)
        A=max(0,((n+1)**2-G.D)//4)
        rw=seated.rootplus(n,n,L-1,h,A,G.hi,G.hz,n-G.lo,min(X.A,X.T))
        packed=tilt.pocket(U,G,2,[near],G.hi,True)
        for p in ps:
            R,O,b2=envelope0(B,2,p)
            R1,O1,b1=envelope0(B,1,p)
            r=min(R1,(R+rw)//2)
            u=min(O1,(O+near)//2,packed-credit[p])
            away.append((O1,O,u,rw))
            enter(p,(R+O+Z-max(0,b2-C))//2,'combined')
            enter(p,r+u,'mixed')
            enter(p,(2*R1+O+near-max(0,min(b1,b2)-C))//2,'mix')
        if dbg:print('miss',h,near,'root',r,'away',away,'adjusted',old)
        if final()[0]<=goal:return final()
    Q=tilt.pocket(B,G,2,[W],G.hi)
    for p in ps:enter(p,Q-credit[p],'holes')
    if final()[0]<=goal:return final()
    # For each alternative use its raw lower bound in the grid-loss test.
    for p in ps:
        val=old[p][0]
        if val<=goal:continue
        held=[]
        for i in range(9):
            target=goal+credit[p]+sum(held)
            full=grid(B,G,L,[target,2*target-W+1])
            if held:full=[max(a,b) for a,b in zip(full,held)]
            if held==full:break
            held=full
            if val-sum(full)<=goal:break
        conservative=max(goal,val-sum(held))
        if dbg:print('held',p,held,'target',goal,'adjusted',val,'left',conservative)
        if conservative<=goal:
            enter(p,conservative,'deficit')
        elif h>k:
            enter(p,central_bounds(B,G,val,Z,held,*away[p],goal,dbg),'located')
        else:
            enter(p,conservative,'deficit')
    return final()
