"""Private-triple pressure on the two-list argument."""
from cover80 import *
import figprice as book
from math import comb

@cache
def np3(n):return comb(n,3)-(n-1)**2//4 if n>=3 else 0
@cache
def first(w):
    vals=[0]
    for d in range(w-1,0,-1):
        for _ in range(w-d):vals.append(vals[-1]+d-1-int(d%2==0))
    assert vals[-1]==np3(w)
    return vals
@lru_cache(100000)
def supply(n,o,z):
    w=n-o
    return np3(n)-np3(w)+first(w)[min(z,w*(w-1)//2)]

@cache
def coefficients(n,L,h):
    assert 5<=L<=7
    H=min(9,max(L,h))
    out=[]
    for q in (14,21,32,42):
        if q<book.P2[L]:continue
        def a(i):return max(0,q-book.P2[i])
        z=max(2*max(0,q-book.P1[i])-a(i) for i in range(L,10))
        out.append((q,a(L),a(H),z))
    return out

def triple(n,o,z,L,h,credits,R,O,W):
    V=supply(n,o,z)+book.fee(n,L)
    return min((2*V+a*R+b*O+w*W-2*(q-b)*credits)//(2*q)for q,a,b,w in coefficients(n,L,h))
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
