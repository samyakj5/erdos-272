"""Joint pressure at a given depth of the distinguished point."""
from expanse80 import *
@lru_cache(160000)
def interval(n,o,z,a,b,e,r,m):
    return bestcell(n,o,z,a,b,e,min(16,r-1),m) if r else INF
def joint(B,G,X,p,val,Z,held,goal,away,rw,dbg):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    assert h>k
    a,b=X.A,X.T
    r0=X.mid
    if min(a,b)<1:return val-sum(held)
    rows=plans(B)[p][0]
    R,O,c=sharp(n,k,h,L,2,G.hi,G.hz,min(a,b),rows,0)
    Rt,Ot,ct=sharp(n,k,h,L,1,G.hi,G.hz,min(a,b),rows,0)
    s=min(a,b)
    vv=marginal(n,k,h,L,2,rows)
    st=marginal(n,k,h,L,1,rows)
    P=min(h,(n-1)//(k-1)) if B.branch==2 and not B.pair else 2
    def put(r,m):
        return max(interval(n,G.hi,G.hz,i,j,G.he,r,m)for i,j in ((a,b),(b,a)))
    def depth(r):
        x=put(r,2)
        v=min(away[1]-max(0,vv-x),max(O-max(0,vv-put(r,m))-2*(P-m)for m in range(2,P+1)))
        w=min(away[0]-max(0,st-x),max(Ot-max(0,st-put(r,m))-(P-m)for m in range(2,P+1)))
        # λ_b is bounded below separately by through-c location.
        loss=sum(map(max,room(n,h,L,r),held))
        return v,w,loss
    def check(r,v,w,loss):
        A1,A2=by_depth(n,h,L,G.hi,G.hz,s,r0,r)
        mark=marks(n,L,s-r,G.hi,G.hz)
        top=min(A1,mark,(A2+rw)//2)
        return min(val,A1+w,(A2+Z+v)//2,top+min(w,away[2]))<=goal+loss
    r=0
    while r<n:
        v,w,loss=depth(r)
        if check(n-1,v,w,loss):return goal
        if not check(r,v,w,loss):
            if dbg:print('joint miss',r,v,w,loss,val,Z)
            return val-sum(held)
        start=r;end=n
        while start+1<end:
            mid=(start+end)//2
            if check(mid,v,w,loss):start=mid
            else:end=mid
        r=end
    return goal
def tighten(B,G,X,s,p,C,W,Z,L,credit,old,held,goal,away,rw,dbg=False):
    import aligned80 as parity80
    n=B.N;k=B.K;h=B.H
    A=max(0,((n+1)**2-G.D)//4)
    R,O,b=pool2(n,k,h,L,2,G.hi,G.hz,s,plans(B)[p][0],0,X.A,X.T)
    if h>k:
        O1,_,U,_=away
        R1,_,b1=pool2(n,k,h,L,1,G.hi,G.hz,s,plans(B)[p][0],0,X.A,X.T)
    charge=held
    if finalprice(n,G,L,h,credit,R,O,W,charge)<=goal:return goal
    for _ in range(3):
        # Under failure the step-two loss is at most f.
        f=old-goal-1-sum(charge)+charge[2]
        assert f>=charge[2]>=0
        def price(T,H,hmin):
            return parity80.chargegrid(n,T-1,H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,L,f,False,hmin,tuple(max(0,old-goal-1-sum(charge))+g for g in charge))
        check=old,sum(charge)
        W=min(W,price(L,h,0))
        Z=min(Z,W)
        if B.K==B.H==6 and L==6 and not B.pair and B.branch==1:
            raw=field.raysweep(X,2)
            old=min(old,(raw+W)//2-credit)
            if dbg:print('COUPLE',raw,W,credit,old)
        if h>k:Z=min(Z,price(L,k,h))
        old=min(old,(R+O+Z-max(0,b-C))//2)
        if B.branch==2 and B.pair:
            r,a,bE=pool2(n,k,h,k,2,G.hi,G.hz,s,plans(B)[0][0],rebate(n,k),X.A,X.T)
            old=min(old,(r+a+Z-max(0,bE-C))//2)
        if h>k:
            near=price(h,h,0)
            U=min(U,(O+near)//2)
            old=min(old,(R+rw)//2+U,R1+U,(2*R1+O+near-max(0,min(b1,b)-C))//2)
        if dbg:print('parity',p,f,W,Z,old,sum(charge),goal)
        if old-sum(charge)<=goal:return goal
        target=goal+credit+sum(charge)
        add=grid(B,G,L,[target,2*target-W+1])
        charge=[max(a,b)for a,b in zip(add,charge)]
        if old-sum(charge)<=goal or finalprice(n,G,L,h,credit,R,O,W,charge)<=goal:return goal
        if check==(old,sum(charge)):break
    if h>k:
        return joint(B,G,X,p,old,Z,charge,goal,away,rw,dbg)
    return old-sum(charge)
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
    s=min(X.A,X.T)
    def envelope0(B,t,p):
        return pool2(n,k,h,L,t,G.hi,G.hz,s,plans(B)[p][0],0,X.A,X.T)
    def enhanced(B,t):
        r,a,f=pool2(n,k,h,k,t,G.hi,G.hz,s,plans(B)[0][0],rebate(n,k),X.A,X.T)
        return r+a,f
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
            if B.branch==1 and h==k and len(credit)==3:
                UPPER[-1]=min(W,one(X,L+1,h)+21)
        for p in ps:
            R,O,b=envelope0(B,t,p)
            enter(p,(R+O-max(0,b-C)+UPPER[p])//t,'reserve')
            if t==2:enter(p,triple(n,G.hi,G.hz,L,h,credit[p],R,O,UPPER[p]),'supply')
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
        r,a,_=envelope0(B,2,p)
        if val>goal and finalprice(n,G,L,h,credit[p],r,a,UPPER[p],[])<=goal:
            enter(p,goal,'prime')
            continue
        Z0=Z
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
        if old[p][0]>goal:
            tight=tighten(B,G,X,s,p,C,W,Z0,L,credit[p],val,held,goal,away[p]if h>k else None,rw if h>k else 0,dbg)
            enter(p,tight,'step2')
    return final()
