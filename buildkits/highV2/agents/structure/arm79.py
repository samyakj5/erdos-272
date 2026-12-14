"""One-label rows avoiding a common ordinary pivot, long core version."""
from functools import cache
from math import isqrt
@cache
def labelmask(left,right,Z,d):
    # Negative interior labels at distance a=1,...,left-1 from the pivot.
    out=0
    for a in range(1,left):
        clear=(d==1 or (left>=3*d and right>=d and Z<(left-2*d)*right and Z<(left-a)*(right-d+1)))
        if not clear:out|=1<<a;continue
        b=max(1,right-d)
        r=min(a*b,a+(left-a)*max(0,right-1-d))
        if r<=Z:out|=1<<a
    return out
@cache
def at(n,h,w,A):
    L=h-1
    mx=(n-1)//(L-1)
    if not A or mx>=4:return 10**6
    if mx>=2 and 2*L-(n+1)//2<3:return 10**6
    if mx==3 and 4*L-2-n<6:return 10**6
    simple=3*L-1-n>=4
    bnd=0
    S=w+1
    for l in range(1,S//2+1):
        r=S-l
        Z=l*r-A
        if Z<0:continue
        if Z//l>=L:return 10**6
        o=n-w
        def wing(a,b):
            m1=labelmask(a,b,Z,1)
            m2=labelmask(a,b,Z,2) if mx>=2 else 0
            m3=labelmask(a,b,Z,3) if mx==3 else 0
            if simple:
                assert mx<3
                return mx*m1.bit_count()+(m2&~m1).bit_count()
            return mx*m1.bit_count()+(m3&~m1).bit_count()+m2.bit_count()
        fee=1+(mx>=2)+3*(mx==3)
        bnd=max(bnd,(o if simple else 2*o)+fee+wing(l,r)+wing(r,l))
    return bnd
@cache
def reserve(n,h,lo,hi,A):
    return max(at(n,h,w,A)for w in range(lo,hi+1))
