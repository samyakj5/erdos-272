"""Delete labels of a large short sunflower from early pair budgets."""
from stitch import *
import walnut,stitch
from math import comb
@cache
def pieces(n,t):
    C=lambda r:inside(n,t,r)
    def partial(j):
        a=7-j
        rem=a*C(a)-a*(comb(a,2)+a*j)
        return max(b*C(8)-8*comb(b,2)+(j-b)*C(8-b)-(8-b)*(comb(j,2)-comb(b,2))+rem for b in range(1,j))
    return partial(6),partial(5),rawcover(n,8,8,8,t,5,7,7)
def densecost(B,X,t,rho,s):
    # Costs include all crooked rows, with central and label savings.
    sixth,partial,fifth=pieces(B.N,t)
    a=t-1
    # m is the true short count and is at most s.
    y=a*s-rho
    u=y if not a else min(y,(a-1)*s+15)
    v=min(y,(a*(180+rho))//5-rho)
    return max(sixth+u,partial+y,fifth+v)-t*gain(B)+3
oldsplit=walnut.separated
def separate(B,X,L,W,upper,given,goal,dbg=False):
    if given or L!=8 or upper<=goal:return oldsplit(B,X,L,W,upper,given,goal,dbg)
    rho=lantern.bounty(X)
    c1=min(upper,min((walnut.other_short(B,t)-(B.N-2)-rho+w)//t for t,w in enumerate(W,1)))
    first=walnut.ordinary_subtract(B,X,L,W,c1,0,goal,dbg)
    s=walnut.short_limit(B,X)
    c2=min(upper,min((densecost(B,X,t,rho,s)+w)//t for t,w in enumerate(W,1)))
    second=walnut.ordinary_subtract(B,X,L,W,c2,gain(B)-s,goal,dbg)
    if dbg:print('buds',s,rho,c1-goal,c2-goal,first-goal,second-goal)
    val=max(first,second)
    if val>goal:return min(val,oldsplit(B,X,L,W,upper,given,goal,dbg))
    return val
walnut.separated=separate
walnut.prior.short_split=separate
