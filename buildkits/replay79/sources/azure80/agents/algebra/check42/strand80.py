"""A mandatory central cell with multiple disjoint hits."""
from coast80 import *
import coast80
@cache
def marginal(n,k,h,L,t,rows):
    K=max(h,L)
    F=rates(n,K,t)
    bonus=INF
    def pay(x,y,i):
        if x*y:
            return min(F[x]-F[x-1]+x-1,F[y]-F[y-1]+y-1,n-K+t)-i
        return INF
    for u,v,j,sv,b in rows:
        if b==0:b=j
        if h>k and b>1:bonus=min(bonus,F[k-1]-F[k-2]+k-3)
        bonus=min(bonus,pay(j-b,k-b,b),pay(u-j,v-j,j))
    return bonus
@lru_cache(120000)
def bestcell(n,o,z,a,b,e,r,m):
    # m different hits in a covered interval missing c, or m=2 in general.
    if a*b<=z+e or (r+1)*min(22,b)<=e:return INF
    def value(i,j):
        x=a-i;y=b-j
        if x*y<=z:return INF
        l=(i+j)//(m-1)
        K=min(x,y)
        return visible(n,o,z,K,a+b-l-K,l)
    # Compute every individual cost. The chosen orientation puts c on the left.
    vals=[value(i,j)for i in range(min(a,r+1))for j in range(min(b,22))]
    return sorted(vals)[e]if e<len(vals)else INF
def exclusion(B,G,X,p,old,Z,held,goal,away,rw,dbg):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    a,b=X.A,X.T
    assert h>k
    if min(a,b)<=0:return old
    r0=X.mid
    rows=plans(B)[p][0]
    R,O,c=sharp(n,k,h,L,2,G.hi,G.hz,min(a,b),rows,0)
    v=marginal(n,k,h,L,2,rows)
    P=min(h,(n-1)//(k-1)) if B.branch==2 and not B.pair else 2
    s=min(a,b)
    def test(r):
        F1,F2=by_depth(n,h,L,G.hi,G.hz,s,r0,r)
        mark=marks(n,L,s-r,G.hi,G.hz)
        value=min(F1+away[0],(F2+Z+O)//2,min(mark,F1,(F2+rw)//2)+away[2])
        return value<=goal+sum(held)
    lo=-1;hi=min(n,max(a,b))
    while lo+1<hi:
        mid=(lo+hi)//2
        if test(mid):lo=mid
        else:hi=mid
    r=min(lo,16)
    for m in range(2,P+1):
        y=max(bestcell(n,G.hi,G.hz,i,j,G.he,r,m)for i,j in [(a,b),(b,a)]) if r>=0 else INF
        if (R+O+Z-max(0,v-y))//2-(P-m)>goal+sum(held):
            if dbg:print('excl miss',P,m,r,y,'val',(R+O+Z-max(0,v-y))//2-(P-m))
            return old
    return goal+sum(held)
def finalprice(n,G,L,h,credit,R,O,W,held):
    V=supply(n,G.hi,G.hz)+book.fee(n,L)
    first=(tuple(held[:8])+(0,)*8)[:8]
    return min((2*(V-virtual(n,G.lo,L,q,first))+a*R+b*O+w*W-2*(q-b)*credit)//(2*q)for q,a,b,w in coefficients(n,L,h))-sum(held)
def tighten(B,G,X,s,p,C,W,Z,L,credit,old,held,goal,away,rw,dbg=False):
    import aligned80 as parity80
    n=B.N;k=B.K;h=B.H
    A=max(0,((n+1)**2-G.D)//4)
    R,O,b=sharp(n,k,h,L,2,G.hi,G.hz,s,plans(B)[p][0],0)
    if h>k:
        O1,_,U,_=away
        R1,_,b1=sharp(n,k,h,L,1,G.hi,G.hz,s,plans(B)[p][0],0)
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
        if h>k:Z=min(Z,price(L,k,h))
        old=min(old,(R+O+Z-max(0,b-C))//2)
        if B.branch==2 and B.pair:
            r,a,bE=sharp(n,k,h,k,2,G.hi,G.hz,s,plans(B)[0][0],rebate(n,k))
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
        old=exclusion(B,G,X,p,old,Z,charge,goal,away,rw,dbg)
        return central_bounds(B,G,old,Z,charge,O1,O,U,rw,goal,dbg)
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
        return sharp(n,k,h,L,t,G.hi,G.hz,s,plans(B)[p][0],0)
    def enhanced(B,t):
        r,a,f=sharp(n,k,h,k,t,G.hi,G.hz,s,plans(B)[0][0],rebate(n,k))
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
            if B.branch==1 and h==k:
                UPPER[-1]=min(W,one(X,L+1,h)+1+k*(k-1))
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
