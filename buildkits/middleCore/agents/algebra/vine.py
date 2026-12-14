"""Support intersections among the seven-element witnesses themselves."""
from frigid import *
import walnut, bud
from ranker import rawcover
from math import comb
from evergreen import inside
from functools import cache
@cache
def others(B,t):
    k=8;n=B.N
    assert k==B.K==B.H==B.V
    C=lambda q:inside(n,t,q)
    def pair(j,u,v):return rawcover(n,k,k,k,t,j,u,v)
    def partial(j,b,u,v):
        a=u-j;r=v-j
        rem=min(a*C(r)-r*(a*j+comb(a,2)),r*C(a)-a*(r*j+comb(r,2)))
        return b*C(8)-8*comb(b,2)+(j-b)*C(7-b)-(7-b)*(comb(j,2)-comb(b,2))+rem
    terms=[pair(j,5,8) for j in range(1,5)]
    terms.extend(pair(j,6,7) for j in range(2,5))
    terms.extend(partial(5,b,6,7)for b in range(2,5))
    terms.append(pair(5,6,7)-t*(gain(B)-(n-2)-5))
    terms.extend(partial(j,b,7,7)for j in range(3,7)for b in range(2,min(j,5)))
    terms.extend(pair(j,7,7)-t*(gain(B)-(n-j)//(7-j))+n-2 for j in range(2,5))
    return max(terms)
walnut.other_short=others
