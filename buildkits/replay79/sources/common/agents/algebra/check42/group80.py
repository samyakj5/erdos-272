"""Simultaneous short-credit and missing-grid descent, all arithmetic integral."""
from depth80 import *
from functools import lru_cache

@cache
def plans(B):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    if B.branch==1:
        P=gain(B)
        # The last coordinate is an unconditional credit for the group.
        many=[(k-2,k,j,0) for j in range(1,k-2)]
        many.extend((k-1,k-1,j,shortgain(B))for j in range(2,k-1))
        few=[(k-1,k,j,P-1)for j in range(1,k-1)]
        few.extend((k,k,j,P)for j in range(2,k-1))
        return ((tuple(few),P-1),(tuple(many),0))
    return ((((k,k,k-1 if B.pair else 1,0),),0),)

@cache
def envelope0(B,t,p):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    through=h>k
    R=rates(n,L,t); F=rates(n,max(h,L),t)
    rows,credit=plans(B)[p]
    def off(u,v,j,saving):
        w=k-int(through)
        a=u-j;b=v-j
        def tails(a,b):
            return a*F[b]-b*(a*j+comb(a,2))
        return (j-1)*F[w]-w*comb(j,2)+min(tails(a,b),tails(b,a))-t*saving
    O=max(off(*r)for r in rows)
    bonus=min(R[h]-R[h-1],min(F[r]-F[r-1]-(k-1)for r in range(1,k+1)))
    return R[h],O,bonus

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
    if h>k:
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
            full=price(B,G,L,[target,2*target-W+1])
            if held:full=[max(a,b) for a,b in zip(full,held)]
            if held==full:break
            held=full
            if val-sum(full)<=goal:break
        conservative=max(goal,val-sum(held))
        if dbg:print('held',p,held,'target',goal,'adjusted',val,'left',conservative)
        if conservative<=goal:
            enter(p,conservative,'deficit')
        elif h>k:
            enter(p,central_bounds(B,G,val,W,held,*away[p],goal,dbg),'located')
        else:
            enter(p,conservative,'deficit')
    return final()
