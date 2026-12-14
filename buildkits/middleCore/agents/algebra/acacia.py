"""Gram rank after deleting all blocks of length at least three."""
from sycamore import *
from ranker import gram
import stitch
oldprice=stitch.price
@cache
def small(n):
    return max(8*s+gram(n-3*s,8) for s in range(n//3+1))
@cache
def part3(n,k,h,t):
    C=lambda q:inside(n,t,q)
    return max(stitch.partial(n,k,h,t),C(8)+2*C(7)-21+5*C(5)-125,
               2*C(8)-8+C(6)-12+5*C(5)-125)
def priced(B,G,goal,level=2,limit=8,dbg=False):
    if B.K!=8 or B.H!=8 or B.branch!=1:
        return oldprice(B,G,goal,level,limit,dbg)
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
        charges=list(stitch.rates(B,L,U,T,reserve,m))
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
    def few(s):
        adj=gain(B)-s
        full=raw-adj
        if s:
            o=G.hi
            I=missing(n-G.lo,G.hz)
            if 2*G.hz>(n-G.lo-1)*(n-G.lo-2):I=comb(n-G.lo,3)
            E=min(o,7)*quill.cold(n,8)+max(0,o-7)*quill.cold(n,7)
            full=min(full,(4*I+11*E+41*U+extra96(n))//96-adj)
        c=solve(min(base,full),adj,s,gross(B)-rho)
        if c<=goal:return c
        cap=lambda t:part3(n,k,B.H,t)-rho
        v=min(full,base,min((cap(t)+w)//t-adj for t,w in enumerate(W,1)))
        part=solve(v,adj,s,cap(2))
        if part>goal:return INF
        thin=solve(min(base,full),adj,s,gross(B)-rho,small(n))
        return max(part,thin)
    return max(poor,few(0),few(8))
stitch.price=priced
