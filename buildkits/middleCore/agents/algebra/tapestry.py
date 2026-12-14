"""Finite pattern shortfalls and arbitrary size-seven and size-eight witness costs."""
from evergreen import *
import evergreen as prev
import fabric2
from ranker import actual,regularunits
from math import comb
from functools import cache
BOOK={
7:[0,0,0,0,0,0,0,0,4,12,19,31,42,56,73,86,103,117,132,149,168,182,198,209,219,233,237,257,257,257,257,257,257,257],
8:[0,0,0,0,0,0,0,0,0,7,16,30,39,47,57,70,87,104,122,137,153,171,187,195,203,209,216,235,235,239,239,242,242,242],
9:[0,0,0,0,0,0,0,0,0,0,9,20,30,41,50,59,71,80,102,110,128,142,159,170,181,184,201,207,207,211,212,212,212,212]}
@cache
def fee(n,L):return fabric2.price(n,BOOK[L])
@cache
def gross(B):
    n=B.N;k=B.K
    if B.branch==2:return B.cost(2)
    return B.cost(2)+2*gain(B)
def entries(B,L,U,T,reg,m=INF,unit=0):
    # m is an upper bound on all size-L crooked members.
    n=B.N
    R=min(T,inside(n,2,B.V))
    for q in (42,32,21):
        f2=lambda l:max(0,q-(21 if l==7 else 32 if l==8 else 42))
        f1=lambda l:max(0,q-(15 if l==7 else 21 if l==8 else 28))
        d=f2(L)
        b=max(2*f1(j)-f2(j) for j in range(L,10))
        v=d*T+b*U
        if B.H>L:
            e=f2(min(B.H,9))
            v=min(v,e*T+(d-e)*R+b*U)
        if m<INF:
            e=f2(L+1)
            c=max(2*f1(j)-f2(j) for j in range(L+1,10))
            c=max(c,2*f1(L)-2*d+e)
            v=min(v,e*T+2*(d-e)*m+c*U)
        yield q,(v+1)//2+q*reg+fee(n,L)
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
    def solve(adjusted,given,reserve,T,m=INF,L0=L):
        if adjusted<=goal:return adjusted
        charges=list(entries(B,L,U,T,reserve,m))
        held=[]
        for i in range(5):
            scores=[]
            for q,val in charges:
                full=region[0]+val
                base=tariff.baseline(B,L0,q,held)
                scores.append((4*((full-base)//q+2)+1+B.budget4())//4+1)
            v=min(adjusted-sum(held),min(scores))
            if dbg:print('fabric',L0,i,'need',given,'reserve',reserve,'U',U,'m',m,'T',T,'raw',adjusted-goal,'held',sum(held),'scores',[x-goal for x in scores],flush=True)
            if v<=goal:return v if i==0 else goal
            if i==4:break
            allow=[(goal+given+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L0,allow)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
        return v
    base=min((B.cost(t)-rho+w)//t for t,w in enumerate(W,1))
    if base<=goal:return base
    raw=blade.skyline(B,G)
    if raw<=goal:return raw
    if B.branch==2:return solve(min(raw,base),0,tariff.reserve(B),gross(B))
    short=min(raw,base,min((little(B,t)-(n-2)-rho+w)//t for t,w in enumerate(W,1)))
    poor=solve(short,0,gain(B),gross(B))
    if poor>goal:return INF
    few=solve(min(base,raw-p),p,k,gross(B))
    if few<=goal:return max(poor,few)
    # Branch one with at most k shorter members. Separate the witness configurations.
    if B.H>k:return few
    heavy=min((min(lantern.hard(B,t)-t*p-rho,B.cost(t)-rho)+w)//t for t,w in enumerate(W,1))
    hardcase=solve(min(heavy,raw-p),p,k,lantern.hard(B,2)-rho)
    if hardcase>goal:return INF
    # The other case: count regular and crooked k-members separately.
    unit,reg=regularunits(n,n,k)
    best=0
    for mode in (2,k-2):
        m,extra=actual(n,k,B.H,mode)
        r=min(m,reg+extra)
        v=solve(min(base,raw-p)-unit+r,p+unit-r,k+r,gross(B),m-r,L+1)
        best=max(best,v)
    return max(hardcase,poor,best)
old=verifier.estimate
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
        if v<=goal:return v,42,'fabric'
    return old(B,G,limit,level,refined,dbg,early)
verifier.estimate=test
if __name__=='__main__':
    for k,v in BOOK.items():
        r=fabric2.pack(fabric2.bag(k,9))
        assert r==v,(k,r,v)
        print('checked',k,r,flush=True)
