"""Refine the non-dense short-member witnesses on eight-member boards."""
from cherry import *
import hazel
initial=hazel.shortrows
@cache
def reduced(B,t):
    assert B.K==B.H==B.V==8
    n=B.N
    def pair(j,u,v):return rawcover(n,8,8,8,t,j,u,v)
    def partial(j,b,u,v,w,L):
        rates=trellis.direct(n,2,L,10)if t==2 and L>=7 else None
        C=lambda q:q*(n-2)-comb(q,2)+rates[q]if rates else inside(n,t,q)
        a=u-j;r=v-j
        rem=min(a*C(r)-r*(a*j+comb(a,2)),r*C(a)-a*(r*j+comb(r,2)))
        return b*C(8)-8*comb(b,2)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))+rem
    adj=(t-1)*max(0,gain(B)-shortreserve(n,8))
    terms=[pair(j,5,8)-adj for j in range(1,5)]
    terms.extend(pair(j,6,7)-adj for j in range(2,5))
    terms.extend(partial(5,b,6,7,8,6)-t*(gain(B)-(n-2)-5) for b in range(1,5))
    terms.extend(partial(5,b,6,7,7,6)-adj for b in range(2,5))
    terms.extend(partial(j,b,7,7,7,7)-t*shortgain(B)for j in range(3,7)for b in range(2,min(j,5)))
    terms.extend(partial(j,b,7,7,8,8)-t*(gain(B)-(n-j)//(7-j))+n-2 for j in range(2,5)for b in range(1,j))
    return min(initial(B,t),max(terms))
hazel.shortrows=reduced
