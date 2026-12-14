"""Prime grid correction to private nonprogression triples at the two thresholds."""
from grain80 import *
@cache
def reg(g,L):
    return sum(min(i,g-i+1)for i in range(L,g+1))
@cache
def tariff(g,L,q,w,r):
    R=reg(g,L)-reg(w,L)
    value=np3(w)+R*q
    r=max(0,r-R)
    for i in range(w,2,-1):
        unit=i-2-i%2
        a=min(i,w+1-i)
        if i<L:value-=a*unit
        else:
            value+=(a if unit>q else min(a,r))*(q-unit)
            r=max(0,r-a)
    return value
@cache
def rate(g,L,q,I,r):
    return max(0,min(tariff(g,L,q,w,r)-np3(min(w,I)) for w in range(g+1))-q*r)
@cache
def virtual(n,o,L,q,first):
    cost=0;applied=[]
    for p in [2,3,5,7]:
        g=1+(n-1)//p
        if g<L:continue
        v=rate(g,L,q,(n-o+p-1)//p,first[p])
        charge=sum(np3((n+p*y-1)//(p*y))for y in applied)
        if v>charge:
            cost+=v-charge
            applied.append(p)
    return cost

def finalprice(n,G,L,h,credit,R,O,W,held):
    V=supply(n,G.hi,G.hz)+book.fee(n,L)
    first=(tuple(held[:8])+(0,)*8)[:8]
    return min((2*(V-virtual(n,G.lo,L,q,first))+a*R+b*O+w*W-2*(q-b)*credit)//(2*q)for q,a,b,w in coefficients(n,L,h))-sum(held)
def tighten(B,G,X,s,p,C,W,Z,L,credit,old,held,goal,away,rw,dbg=False):
    import parity80
    n=B.N;k=B.K;h=B.H
    A=max(0,((n+1)**2-G.D)//4)
    R,O,b=rays(n,k,h,L,2,G.hi,G.hz,s,plans(B)[p][0],0)
    if h>k:
        O1,_,U,_=away
        R1,_,b1=rays(n,k,h,L,1,G.hi,G.hz,s,plans(B)[p][0],0)
    charge=held
    if finalprice(n,G,L,h,credit,R,O,W,charge)<=goal:return goal
    for _ in range(3):
        # Under failure the step-two loss is at most f.
        f=old-goal-1-sum(charge)+charge[2]
        assert f>=charge[2]>=0
        def price(T,H,hmin):
            return parity80.chargegrid(n,T-1,H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,L,f,False,hmin)
        check=old,sum(charge)
        W=min(W,price(L,h,0))
        Z=min(Z,W)
        if h>k:Z=min(Z,price(L,k,h))
        old=min(old,(R+O+Z-max(0,b-C))//2)
        if B.branch==2 and B.pair:
            r,a,bE=rays(n,k,h,k,2,G.hi,G.hz,s,plans(B)[0][0],rebate(n,k))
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
    if h>k:return central_bounds(B,G,old,Z,charge,O1,O,U,rw,goal,dbg)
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
        return rays(n,k,h,L,t,G.hi,G.hz,s,plans(B)[p][0],0)
    def enhanced(B,t):
        r,a,f=rays(n,k,h,k,t,G.hi,G.hz,s,plans(B)[0][0],rebate(n,k))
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
