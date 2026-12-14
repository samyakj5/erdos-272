"""A repeated five-term core among shorter members."""
from loch import *
import loch
@cache
def compulsory(n,h,m,q,rho):
    rates=trellis.direct(n,2,7,10)
    C=lambda b:b*(n-2)-comb(b,2)+rates[b]
    r=7-int(h>7)
    def hit(j):return C(h)+(j-1)*C(r)-r*comb(j,2)
    high=(n-4)//2
    d=m-high+1
    assert d>=2 and m>=8
    sharp=hit(4)+C(2)-8+compulsory_price(n,2,d,5)
    star=max(hit(b)+(5-b)*C(7-b)-(7-b)*(10-comb(b,2))for b in range(1,5))+compulsory_price(n,2,m,5)
    return max(sharp+(rho if d<=2*q+1 else 0),star+(rho if m<=2*q+1 else 0))
def waves(B,X):
    n=B.N;h=B.H
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    for i,c,g,f in loch.stages(B,X):
        if i!=5 or gain(B)-g<=(n-4)//2:
            yield i,c,g,f
            continue
        first=(n-4)//2+1
        yield i,c,gain(B)-first+1,f
        top=gain(B)-g
        while first<=top:
            high=min(top,first+4)
            v=compulsory(n,h,first,X.mid,rho)
            yield i,min(c,v),gain(B)-high,f
            first=high+1
windward.alternatives=waves
