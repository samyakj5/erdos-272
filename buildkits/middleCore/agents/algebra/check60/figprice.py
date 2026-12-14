"""Standalone low-size prices; import without changing any existing estimators."""
from functools import cache
from math import comb
BOOK={
7:[0,0,0,0,0,0,0,0,4,12,19,31,42,56,73,86,103,117,132,149,168,182,198,209,219,233,237,257,257,257,257,257,257,257],
8:[0,0,0,0,0,0,0,0,0,7,16,30,39,47,57,70,87,104,122,137,153,171,187,195,203,209,216,235,235,239,239,242,242,242],
9:[0,0,0,0,0,0,0,0,0,0,9,20,30,41,50,59,71,80,102,110,128,142,159,170,181,184,201,207,207,211,212,212,212,212]}
@cache
def fee(n,L):
    res=(LOW if L<7 else BOOK)[L]
    return sum(res[min((n-1)//g+1,len(res)-1)] for g in range(1,n))
P1=(0,)*5+(6,10,15,21,28)
P2=(0,)*5+(7,14,21,32,42)
def rates(n,L,h,U,T,R,reserve,m=None):
    """Yield price and charge. U=#f1, T=total clipped units, R=clipped units through c.
    These upper bounds concern crooked rows of size >=L only.
    Pay all shorter rows and pairs in reserve. Optionally m bounds
    the exact length-L crooked members having f≥2.
    """
    assert 5<=L<=9 and 60<=n<=119
    R=min(T,R);U=min(T,U)
    for q in (42,32,21,14):
        if q<P2[L]:continue
        a=lambda i:max(0,q-P2[min(i,9)])
        b=lambda i:max(0,q-P1[min(i,9)])
        d=a(L)
        z=max(2*b(i)-a(i) for i in range(L,10))
        v=d*T+z*U
        if h>L:
            e=a(h)
            v=min(v,e*T+(d-e)*R+z*U)
        if m is not None:
            e=a(L+1)
            x=max(2*b(i)-a(max(L+1,i)) for i in range(L,10))
            v=min(v,e*T+2*(d-e)*m+x*U)
            if h>L+1:
                f=a(h)
                v=min(v,f*T+(e-f)*R+2*(d-e)*m+x*U)
        yield q,(v+1)//2+q*reserve+fee(n,L)
def root(n,L,h,U,R,reserve,j,loss):
    """j=9 or 10. Pass loss=smaller or united_loss as in oak.bill."""
    assert 5<=L<=9 and h>=j>=L and j in (9,10)
    q,b=(48,40)if j==9 else (63,54)
    d=max(0,q-P2[L]) if L<j else 0
    z=max([b]+[q-2*P1[i]+P2[i]for i in range(L,j)])
    return q,(d*R+z*U+1)//2+loss+fee(n,L)+q*reserve
LOW={
6:[0, 0, 0, 0, 0, 0, 0, 4, 8, 16, 20, 37, 54, 67, 83, 108, 129, 137, 152, 171, 188, 196, 213, 224, 236, 244, 250, 266, 266, 270, 271, 271, 271, 271],
5:[0, 0, 0, 0, 0, 0, 1, 6, 10, 19, 26, 42, 61, 81, 96, 112, 133, 144, 159, 173, 192, 203, 217, 230, 237, 251, 254, 265, 265, 275, 275, 275, 275, 275],
}
