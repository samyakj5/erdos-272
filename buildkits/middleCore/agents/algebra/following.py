"""Prescribed sizes of shorter members in the seven-member alternatives."""
from breakerline import *
@cache
def short45(n,h):
    r=7-int(h>7)
    rate=trellis.direct(n,2,7,10)
    C=lambda q:q*(n-2)-comb(q,2)+rate[q]
    def pair(u,v,j):
        a=u-j;b=v-j
        return C(h)+(j-1)*C(r)-r*comb(j,2)+min(a*C(b)-b*(a*j+comb(a,2)),b*C(a)-a*(b*j+comb(b,2)))
    return max(pair(4,7,j)for j in range(1,4))
@cache
def reg5(n):
    return max(sum(max(0,min(i-g//d,(n-1)//d+2-i)) for d in range(2,g+1) if g%d==0 for i in (5,6))for g in range(1,n))
def alternatives(B,X):
    n=B.N
    for i,(c,g)in enumerate(alternative(B,X)):
        if i==3:
            yield i,min(c,short45(n,B.H)),g,False
            g=max(g,gain(B)-current.bounded(n,7,5))
        elif i>=4:
            g=max(g,gain(B)-current.bounded(n,7,6))
        yield i,c,g,i==3
