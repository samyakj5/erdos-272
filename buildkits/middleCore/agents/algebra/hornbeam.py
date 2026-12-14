"""Central discount at minimum size eight on the fractional witness cases."""
from junco import *
import woodbine
@cache
def two_short(n):
    rates=trellis.direct(n,2,8,10)
    C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    def base(j,b):
        a=7-j
        return b*C(8)-8*comb(b,2)+(j-b)*C(8-b)-(8-b)*(comb(j,2)-comb(b,2))+a*C(a)-a*a*(a+2*j-1)//2
    return max(max(base(j,j)for j in range(2,6)),max(base(6,b)for b in range(1,6)))
def priced(B,G,goal,level=2,limit=8,dbg=False):
    if B.K!=8 or B.H!=8 or B.branch!=1:
        return acacia.oldprice(B,G,goal,level,limit,dbg)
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
            vals=acacia.stepcosts(B,G,L,allow)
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
        ar.gridloss=lambda B,L,allow:sum(acacia.stepcosts(B,G,L,allow))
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
        if s==8:
            T=two_short(n)-rho-(3 if rho>0 else 0)
            band=solve(min(base,full,(T+U)//2-adj),adj,s,T)
            rare=solve(min(base,full),adj,s,gross(B)-rho,2*(n-2))
            return max(band,rare)
        c=solve(min(base,full),adj,s,gross(B)-rho)
        if c<=goal:return c
        cap=lambda t:acacia.part3(n,k,B.H,t)-rho-(3 if t==2 and rho>0 else 0)
        v=min(full,base,min((cap(t)+w)//t-adj for t,w in enumerate(W,1)))
        part=solve(v,adj,s,cap(2))
        if part>goal:return INF
        thin=solve(min(base,full),adj,s,gross(B)-rho,acacia.small(n))
        return max(part,thin)
    return max(poor,few(0),few(1),few(8))
woodbine.priorprice=priced
