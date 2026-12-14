from functools import lru_cache,cache
from pier79 import private
from math import isqrt
@cache
def exceptions(n,l,r):
    # Left and right internal widths l,r counting c.
    w=l+r-1
    def wing(a,b):
        # Exterior to the right, internal width a, opposite width b.
        part=[0]
        for g in range(a,a+n-w):
            t=0
            if g%2==0:
                t+=int(g<b)
                t+=sum(g%(2*d)==0 and g-2*d<a for d in range(1,1+min((a-1)//2,g//4)))
            part.append(part[-1]+t)
        return part
    pos,neg=wing(r,l),wing(l,r)
    return max(u+v for u,v in zip(pos,neg[::-1]))
@lru_cache(200000)
def fine(n,h,w,A,m,E):
    if m or A<=0:return private(n,h,w,A,m,E)
    R=h*(2*n-3-h)//2
    if (w+1)**2<4*A:return R+1
    gap=isqrt((w+1)**2-4*A)
    small=(w+2-gap)//2
    o=n-w
    best=R+1
    for l in range(small,1+(w+1)//2):
        r=w+1-l
        z=l*r-A-1-int(l>1)-int(r>1)
        if z<0:continue
        fee=exceptions(n,l,r)
        best=min(best,R-z-(o*(n-2)+fee+E)//2)
    return max(0,best)
