"""A common five-term support on six- and seven-members constrains the eights."""
from linden import *
import linden
from ranker import rawcover
from math import comb
@cache
def shortrows(B,t):
    k=8;n=B.N
    assert k==B.K==B.H==B.V
    C=lambda q:inside(n,t,q)
    def pair(j,u,v):return rawcover(n,k,k,k,t,j,u,v)
    def partial(j,b,u,v,w=7):
        a=u-j;r=v-j
        rem=min(a*C(r)-r*(a*j+comb(a,2)),r*C(a)-a*(r*j+comb(r,2)))
        return b*C(8)-8*comb(b,2)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))+rem
    terms=[pair(j,5,8) for j in range(1,5)]
    terms.extend(pair(j,6,7) for j in range(2,5))
    terms.extend(partial(5,b,6,7,8)-t*(gain(B)-(n-2)-5)for b in range(1,5))
    terms.extend(partial(5,b,6,7)for b in range(2,5))
    terms.extend(partial(j,b,7,7)for j in range(3,7)for b in range(2,min(j,5)))
    terms.extend(pair(j,7,7)-t*(gain(B)-(n-j)//(7-j))+n-2 for j in range(2,5))
    return max(terms)
def credit(B,X,L,W,upper,given,goal,dbg=False):
    if given or L!=8 or upper<=goal:return linden.permit(B,X,L,W,upper,given,goal,dbg)
    assert B.K==B.H==B.V==8 and B.branch==1 and not B.through
    n=B.N;G=X.G
    old=walnut.other_short
    walnut.other_short=shortrows
    try:val=linden.permit(B,X,L,W,upper,given,goal,dbg)
    finally:walnut.other_short=old
    if val>goal:return val
    rho=lantern.bounty(X)
    s=n+3
    T=lambda t:rawcover(n,8,8,8,t,5,6,7)-rho-(n-2)
    bound=min(upper,min((T(t)+w)//t-gain(B)+s for t,w in enumerate(W,1)))
    extra=walnut.ordinary_subtract(B,X,L,W,bound,gain(B)-s,goal,dbg)
    if extra>goal:
        U=nr.inner_near(X,1)
        region=tariff.projected(n,n,G)
        if not region:return -1
        charges=list(stitch.rates(B,L,U,T(2),s,3*(n-2)))
        held=[]
        for i in range(6):
            u=min((4*((region[0]+v-6*(n-2)-tariff.baseline(B,L,q,held))//q+2)+1+B.budget4())//4+1 for q,v in charges)
            if dbg:print('hazel',i,u-goal,sum(held))
            extra=min(extra,max(goal,u))
            if i==5 or extra<=goal:break
            allow=[(goal+gain(B)-s+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L,allow)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
    return max(val,extra)
walnut.separated=credit
walnut.prior.short_split=credit
