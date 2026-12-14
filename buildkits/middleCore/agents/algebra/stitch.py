"""Separate partial supports of large intersections among short members."""
from tapestry import *
import tapestry, walnut
from ranker import rawcover
@cache
def mass2(n,k,h):
    # Apply only when no partial witness meets a common set of size at least four.
    d=lambda m:max(0,(m-2)//(k-3))
    if h>k:return h*d(n)
    def light(m):
        if m<k:return 0
        x=d(m)
        if x<=k:return k*k*x
        return max(k**3,25*x,5*k*k+14*(x-k))
    return max(k*s+(min(light(n-4*s),(k-4)**2*d(n-4*s)) if s else light(n)) for s in range(n//4+1))
@cache
def partial(n,k,h,t):
    E=[]
    C=lambda a:inside(n,t,a)
    r=k-int(h>k)
    for j in range(4,k-1):
        a=k-j
        for b in range(1,j):
            v=C(h)+(b-1)*C(r)-r*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))
            v+=a*C(a)-a*a*(a+2*j-1)//2
            E.append(v)
    return max(E)
@cache
def short_credits(B):
    k=B.K;n=B.N
    if B.branch==1:return 0
    m=tariff.reserve(B)
    r=regularunits(n,n,k)[1]
    return max(0,m-r)
def rates(B,L,U,T,reserve,m=INF):
    n=B.N
    H=B.H
    paid=short_credits(B)
    R=min(T,inside(n,2,B.V))
    for q in (42,32):
        f2=lambda l:max(0,q-(21 if l==7 else 32 if l==8 else 42))
        f1=lambda l:max(0,q-(15 if l==7 else 21 if l==8 else 28))
        d=f2(L)
        b=max(2*f1(j)-f2(j) for j in range(L,10))
        v=d*(T-paid)+b*U
        if H>L:
            e=f2(min(H,9))
            v=min(v,e*(T-paid)+(d-e)*(R-paid)+b*U)
        if m<INF:
            e=f2(L+1)
            c=max(2*f1(j)-f2(j) for j in range(L+1,10))
            c=max(c,2*f1(L)-e)
            v=min(v,e*(T-paid)+2*(d-e)*m+c*U)
            if H>L+1:
                v=min(v,e*(R-paid)+2*(d-e)*m+c*U)
        yield q,(v+1)//2+q*reserve+fee(n,L)-11*paid
def price(B,G,goal,level=2,limit=8,dbg=False):
    n=B.N;k=B.K;L=B.lower()
    assert 7<=k<=8 and n==B.M and k==B.U and not B.through
    region=tariff.projected(n,n,G)
    if not region:return -1
    X=Geometry(B,G,level)
    U=X.near(1)
    rho=lantern.bounty(X)
    stop=min((L-2)//3+1,limit)
    W=[0]+list(accumulate(X.near(i)for i in range(1,stop)))
    p=gain(B)-k
    def solve(adjusted,given,reserve,T,m=INF):
        if adjusted<=goal:return adjusted
        charges=list(rates(B,L,U,T,reserve,m))
        held=[]
        for i in range(6):
            scores=[]
            for q,val in charges:
                full=region[0]+val
                base=tariff.baseline(B,L,q,held)
                scores.append((4*((full-base)//q+2)+1+B.budget4())//4+1)
            v=min(adjusted-sum(held),min(scores))
            if dbg:print('fees',L,i,'need',given,'reserve',reserve,'U',U,'m',m,'T',T,'raw',adjusted-goal,'held',sum(held),'scores',[x-goal for x in scores],flush=True)
            if v<=goal:return v if i==0 else goal
            if i==5:break
            allow=[(goal+given+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L,allow)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
        return v
    base=min((B.cost(t)-rho+w)//t for t,w in enumerate(W,1))
    if base<=goal:return base
    raw=blade.skyline(B,G)
    if raw<=goal:return raw
    if B.branch==2:
        return solve(min(raw,base),0,tariff.reserve(B),gross(B)-rho)
    short=min(raw,base,min((little(B,t)-(n-2)-rho+w)//t for t,w in enumerate(W,1)))
    poor=solve(short,0,gain(B),gross(B)-rho)
    if poor>goal and k==8 and B.H==8:
        save=ar.gridloss
        ar.gridloss=lambda B,L,allow:sum(stepcosts(B,G,L,allow))
        try:
            poor=min(poor,walnut.separated(B,X,L,W,short,0,goal,dbg))
        finally:ar.gridloss=save
    if poor>goal:return INF
    few=solve(min(base,raw-p),p,k,gross(B)-rho)
    if few<=goal:return max(poor,few)
    # Either some pair of f >= 2 members meets in at least 4 points
    # and has a partial witness, or all such intersections are blocks.
    cap=lambda t:partial(n,k,B.H,t)-rho
    v=min(raw-p,base,min((cap(t)+w)//t-p for t,w in enumerate(W,1)))
    part=solve(v,p,k,cap(2))
    if part>goal:return INF
    thin=solve(min(base,raw-p),p,k,gross(B)-rho,mass2(n,k,B.H))
    return max(poor,part,thin)
def test(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if level:
        if early is None:early=(B.budget4()+G.minimum(B.N))//4
        if G.lo==G.hi and G.hi<B.N and G.la==G.ha and (B.N-G.hi+1-G.la)%2:
            return early,0,'parity'
        goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
        previous=Geometry.near
        Geometry.near=nr.inner_near
        try:v=price(B,G,goal,level,limit,dbg)
        finally:Geometry.near=previous
        if v<=goal:return v,42,'stitch'
    return old(B,G,limit,level,refined,dbg,early)
verifier.estimate=test
