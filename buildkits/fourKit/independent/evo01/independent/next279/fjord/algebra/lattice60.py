"""One large ordinary interval gives an unconditional fixed-pair reserve."""
from lattice59 import *
@cache
def reserve(n,a):
    # Position c lies in some ordinary interval with at least a terms.
    # Its first B-hit has gap g. Every point between them is on ray g.
    # All available exterior discounts can be overestimated by extending
    # both sides to length n.
    return min(floorcost(g,g,n,n,l,m-l)
       for g in range(1,n)
       for m in [max(0,a-1-g)] for l in range(m+1))
@lru_cache(2000)
def anchor(n,c,a,o,z,h):
    if c<o:return 0
    # If c is left of p use leftmost interval, else use rightmost.
    # Exact start 0..o (or endpoint >=n-1-o); may be longer.
    v=rates(n,c,o,z,h)
    best=n
    for left in range(o+1):
        for sign in [-1,1]:
            u=c if sign==1 else n-1-c
            if u<left or u>=n-a+1:continue
            r=max(left+a-1,u)
            for x in range(left,n):
                if x==u:continue
                g=abs(x-u)
                i,j=sorted([x,u])
                best=min(best,max(v[x if sign==1 else n-1-x],
                    floorcost(g,g,i,n-1-j,i-left,max(0,r-j))))
    return best
