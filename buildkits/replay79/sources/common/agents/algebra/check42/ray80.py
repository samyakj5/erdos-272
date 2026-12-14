"""Prices for a complete bipartite hit list, ordered by gap."""
from mark80 import *
from chainpair import groups,adjust,rebate as group_rebate,phi,width,chains
@cache
def unpruned(N,t,k):
    tab={}
    size=k-t+1
    for g in range(2,N):
        for grp,bd,sz in groups(g):
            if not grp:continue
            U=grp[0][1]
            if sum(len(ps)==1 and u==ps[0]for u,d,ps in U)<2:continue
            step=(1<<g)+sum(1<<d for u,d,ps in U)
            bill=bd*t-sz-adjust(g,t,N,grp)
            for h,L in grp:
                r=min(2*t,(N-1-g)//(g//h))
                bill+=sum(len(ps)==1 and u//h==ps[0] for u,d,ps in L)*r-group_rebate(h,t,r)
            least=max(2+sz,size+(size+1)//3)
            slots={u:max(least,size+sum(phi(v) for v,e,qs in U if u%v))
                for u,d,ps in U if 1+(N-1)//d>=size}
            best=-1000000
            for v in {least,*slots.values()}:
                if v>N:continue
                raw=bd*t
                for h,L in grp:
                    r=min(2*t,(N-1-g)//(g//h))
                    raw+=r*width(tuple(u//h for u,d,ps in L if slots.get(u,N+1)<=v))
                best=max(best,raw-v+2)
            active=tuple(slots.keys())
            cap=bd*t+2-least
            while active:
                def trial(v):
                    interior=sum(phi(u)for u,d,ps in U if v%u)
                    cost=100000
                    for path in chains(v):
                        amt=bd*t+t-k+2-interior
                        for h,L in grp:
                            r=min(2*t,(N-1-g)//(g//h))
                            amt+=r*width(tuple(u//h for u,d,ps in L if u in active and u not in path))
                        cost=min(cost,amt)
                    return cost
                value,v=min((trial(v),v)for v in active)
                cap=max(cap,value)
                if cap>=min(bill,best):break
                active=tuple(u for u in active if u!=v)
            b=min(bill,best,cap)+k-2-t
            if b>0:tab[step]=max(b,tab.get(step,0))
    return tuple(sorted(tab.items()))

@cache
def oneway(n,K,t,m):
    seq=[r for r in unpruned(n,t,K)if r[0].bit_length()-1>m]
    @cache
    def rec(i,used):
        if i==len(seq):return 0
        x,w=seq[i]
        v=rec(i+1,used)
        if not x&used:v=max(v,w+rec(i+1,used|x))
        return v
    return rec(0,0)

@cache
def costs(n,K,t):
    # Values of m worth testing after the visible-edge comparison.
    cur=oneway(n,K,t,0)
    out=[]
    for g in sorted(set(mask.bit_length()-1 for mask,val in unpruned(n,t,K))):
        v=oneway(n,K,t,g)
        if v<cur:out.append((g,v));cur=v
    return tuple(out)

@lru_cache(200000)
def cutoff(n,K,t,o,z,s,pre):
    maxprior=n-K+t-pre
    Q=oneway(n,K,t,0)
    if s<=0:return Q
    for g,u in reversed(costs(n,K,t)):
        if g>=s:continue
        if mosaic.exact(n-s,g)>maxprior:continue
        if visible(n,o,z,s-g,s,g)<=maxprior:return u
    return Q

@lru_cache(500000)
def cross(n,K,t,o,z,s,j,a,b):
    F=rates(n,K,t)
    if a*b==0:return 0
    cost=min(a*F[b]-b*(a*j+comb(a,2)),b*F[a]-a*(b*j+comb(b,2)))
    v=a+b-1
    P=oneway(n,K,t,0)
    p=cutoff(n,K,t,o,z,s,j+v-1)
    upper=a*b*(n-K+t-j)-b*comb(a,2)-a*comb(b,2)
    return min(cost,upper+min(o,v)*P+max(0,v-o)*p)

@lru_cache(400000)
def rays(n,k,h,L,t,o,z,s,rows,rebate_value):
    K=max(h,L)
    R=rates(n,L,t);F=rates(n,K,t)
    def off(u,v,j,saving,b):
        w=k-int(h>k)
        if b==0:b=j
        return ((b-1)*F[w]-w*comb(b,2)+cross(n,K,t,o,z,s,b,j-b,k-b)
                +cross(n,K,t,o,z,s,j,u-j,v-j)-max(t*saving,rebate_value))
    O=max(off(*r)for r in rows)
    bonus=min(R[h]-R[h-1],min(F[r]-F[r-1]-(k-1)for r in range(1,k+1)),n-K+t-k+1)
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
