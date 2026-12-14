"""Refined overlap and reserve choices. The grammar in window80 remains unchanged."""
from window80 import *
from functools import cache

# The fourth term records the short-member credit.
# The fifth is |E∩F∩G|; G has size at most k. Zero means two witnesses.
@cache
def plans(B):
    n=B.N;k=B.K;h=B.H
    if B.branch==1:
        P=gain(B)
        many=[(k-2,k,j,0,0)for j in range(1,k-2)]
        many.extend((k-1,k-1,j,shortgain(B),0)for j in range(2,k-2))
        many.extend((k-1,k-1,k-2,shortgain(B),b)for b in range(1,k-2))
        few=[(k-1,k,j,P-1,0)for j in range(1,k-1)]
        many.extend((k-1,k-1,j,P-k,0)for j in range(2,k-1))
        if h==k:
            few.extend((k,k,j,P,b) for j in range(2,k)for b in range(1,j))
            simple=[(k,k,j,P,0)for j in range(2,k-1)]
            return ((tuple(few),P-1),(tuple(many),0),(tuple(simple),P))
        few.extend((k,k,j,P,0)for j in range(3,k-1))
        return ((tuple(few),P-1),(tuple(many),0),(((k,k,2,P,0),),P))
    if B.pair:
        paired=[(k,k,k-1,0,b) for b in range(1,k-1)]
        if h==k:paired.append((k,k,k-1,n-k-1,0))
        return ((tuple(paired),0),)
    return ((((k,k,1,0,0),),0),)

@cache
def envelope0(B,t,p):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    R=rates(n,L,t); F=rates(n,max(h,L),t)
    rows,credit=plans(B)[p]
    def off(u,v,j,saving,b):
        w=k-int(h>k)
        x=u-j;y=v-j
        def tails(a,b):
            return a*F[b]-b*(a*j+comb(a,2))
        if b==0:b=j
        return ((b-1)*F[w]-w*comb(b,2)+(j-b)*F[k-b]-
                (k-b)*(comb(j,2)-comb(b,2))+min(tails(x,y),tails(y,x))-t*saving)
    O=max(off(*r)for r in rows)
    bonus=min(R[h]-R[h-1],min(F[r]-F[r-1]-(k-1)for r in range(1,k+1)))
    return R[h],O,bonus

@cache
def regular(n,k):
    # Absence of overlaps in 3..k-2. Starts in an interval of length w.
    from itertools import combinations
    @cache
    def pack(w):
        return max([0]+[a for a in range(1,w+1)if any(all(j-i in (1,k-2,k-1)for i,j in combinations(s,2)) for s in combinations(range(w),a))])
    a=[0,0]
    for d in range(2,(n-1)//(k-1)+1):
        w=min(k,2+(n-1)//d-k)
        a.append(w-pack(w))
    return a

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
