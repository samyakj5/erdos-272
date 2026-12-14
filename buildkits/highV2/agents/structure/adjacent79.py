"""Rooted allowance from injective nearest edges."""
from functools import lru_cache
from math import isqrt
stages=(0,1,4,8,12,16,24,120)
@lru_cache(200000)
def rooted(n,h,w,A,m):
    if A<=0:return 0
    o=n-w
    if o>=h:return 0
    def star(t):return t*(2*n-3-t)//2
    R=star(h)
    if (w+1)**2<4*A:return R+1
    gap=isqrt((w+1)**2-4*A)
    a=(w+2-gap)//2
    if m==0:return max(0,R-star(o)-((w+1)**2//4-A)+1+2*(a>=2))
    top=stages[stages.index(m)+1]-1
    best=R+1
    for l in range(a,min(w+1-a,w+1-h)+1):
        r=w+1-l
        total=l*r-A
        t=min(l,h-1)
        if l<=top and total>=t*(h-1)-t*(t-1)//2:return 0
        hi=min(top,l-1)
        if hi<m:continue
        p=min(h-1,m)
        debt=p*(h-1)-p*(p-1)//2+(m==1)
        if total<debt:continue
        Z=total-(h-1)-min(h-2,m-1)-(m==1)
        if Z<0:continue
        d=l-hi
        u=min(r-1,Z//d)
        if o+u>=h:return 0
        # max over all u of star(o+u)+Z-u*d occurs at this largest value,
        # since r>=h and d<=l-1.
        best=min(best,R-star(o+u)-Z+u*d)
        if best<=0:return 0
    return max(0,best)
