from functools import lru_cache
from active101 import best
from active99 import none
from profit96 import benefit
from math import isqrt
@lru_cache(50000)
def permitted(Q,i,j,d):
    g=i+j
    return sum({1<<(x%d)for x in range(i,-Q,-g)} | {1<<(x%d)for x in range(i+g,Q,g)})
@lru_cache(4000)
def grid(Q,r,s,d,h):
    return tuple(tuple(int(bool((1<<h)&permitted(Q,i,j,d)))for j in range(s+1,Q))for i in range(r+1,Q))
@lru_cache(6000)
def ok(Q,r,s,h2,h3,h5):
    x=grid(Q,r,s,2,h2);y=grid(Q,r,s,3,h3)
    if h5<0:return tuple(tuple(a&b for a,b in zip(u,v))for u,v in zip(x,y))
    z=grid(Q,r,s,5,h5)
    return tuple(tuple(a&b&c for a,b,c in zip(u,v,w))for u,v,w in zip(x,y,z))
@lru_cache(40000)
def price(Q,r,s,H,m=3):
    return max(best(H,ok(Q,r,s,i,j,h))for i in range(2)for j in range(3)for h in (range(5)if m==5 else [-1]))
@lru_cache(20000)
def credit(Q,r,s,H,e,o,h):
    ans=0
    for x in range(1,1+min(h,2*Q-3-r-s,Q-2+e//(Q-1)-r-s,Q-2+H//(Q-1))):
        t=min(x,(isqrt(8*(H-x)+1)+1)//2)
        if t<2:ans=max(ans,x*o);continue
        extra=min(h-x,x*(t-1))
        m,z=divmod(extra,t-1)
        ans=max(ans,m*benefit(o,t)+(x-m)*o+benefit(o,1+z)-o)
    return ans
@lru_cache(15000)
def extent(n,L,o,A,T,Q,r,s,e,H,ext,surplus,wet,dry,D,cut,b,limit):
    need=(wet+2*(H*D-cut))//(2*b)
    old=need+ext
    raw=(dry+2*(H*D-cut))//(2*b)+ext
    d2=none(n,L,A,T,Q,2);d3=none(n,L,A,T,Q,3)
    if raw-min(d2,d3)>limit:return False
    for m in (3,5):
        if m==5:
            d5=none(n,L,A,T,Q,5)
            if (old if r+s<4 else raw)-d5>limit:return False
        x=price(Q,r,s,H,m)
        if need+(o*x+min(o*x,surplus,credit(Q,r,s,H,e,o,x))+1)//2<=limit:return True
    return False
