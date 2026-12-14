"""Through-c clipped and count prices for intersecting horizons."""
from apex80 import *
@cache
def table(n,L):
    t=L-2
    before=[0]
    for g in range(1,n):
        fee=2*sum(gcd(j,g//d)>1 for d in range(1,g+1)if g%d==0 for j in range(2,t+1))
        before.append(before[-1]+fee+n-2)
    out=[]
    for o in range(n):
        z=0
        for c in range(n):
            for a in range(max(0,o-(n-1-c)),min(c,o)+1):
                z=max(z,before[c]+before[n-1-c]-before[c-a]-before[n-1-c-o+a])
        out.append(z//t)
    return out

@lru_cache(500000)
def marks(n,L,d,o,z):
    if d<=0 or o>=n:return INF
    T=table(n,L)
    return max(T[o+s]+z-d*s for s in range(min(z//d,n-o-1)+1))

def central_bounds(B,G,old,W,charges,off1,off2,other,rootcharge,goal,dbg=False):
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
        mark=marks(n,L,a-r,G.hi,G.hz)
        rmax=min(mark,f1,(f2+rootcharge)//2)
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

@cache
def rebate(n,k):
    return n-sum(min(2,2+(n-1)//b-k)for b in range(2,(n-1)//(k-1)+1))

@cache
def enhanced(B,t):
    # Measured set plus all crooked k-members, summed only in the first-hit bound.
    n=B.N;k=B.K;h=B.H
    R=rates(n,k,t);F=rates(n,max(k,h),t)
    j=k-1;w=k-int(h>k)
    def cost(b):
        return ((b-1)*F[w]-w*comb(b,2)+(j-b)*F[k-b]-
                (k-b)*(comb(j,2)-comb(b,2))+F[1]-j-rebate(n,k))
    res=max(cost(b)for b in range(1,j))
    if h==k:res=max(res,(j-1)*F[k]-k*comb(j,2)+F[1]-j-t*(n-k-1))
    bonus=min(R[h]-R[h-1],min(F[r]-F[r-1]-(k-1)for r in range(1,k+1)))
    return R[h]+res,bonus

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
    UPPER=[0]*len(credit)
    W=0
    def enter(p,v,why):
        old[p]=min(old[p],(v,why))
    def final():
        v,why=max(old)
        return v,0,why
    for t in (1,2):
        if t>1:
            W=one(X,L,h)
            UPPER=[W]*len(credit)
            if B.branch==1 and h==k:
                UPPER[-1]=min(W,one(X,L+1,h)+1+k*(k-1))
        for p in ps:
            R,O,b=envelope0(B,t,p)
            enter(p,(R+O-max(0,b-C)+UPPER[p])//t,'reserve')
        if B.branch==2 and B.pair:
            cost,discount=enhanced(B,t)
            enter(0,(cost+W-max(0,discount-C))//t,'rebate')
        if final()[0]<=goal:return final()
        raw=field.raysweep(X,t)
        for p in ps:enter(p,(raw+UPPER[p])//t-credit[p],'field')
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
        if B.branch==2 and B.pair:
            cost,discount=enhanced(B,2)
            enter(0,(cost+Z-max(0,discount-C))//2,'rebate')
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
        W=UPPER[p]
        for i in range(9):
            target=goal+credit[p]+sum(held)
            full=grid(B,G,L,[target,2*target-W+1])
            if p==2 and h>k:
                full=[max(a,b)for a,b in zip(full,regular(n,k))]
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
