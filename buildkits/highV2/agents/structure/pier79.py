"""Exterior pair fixed-charge estimate with two private marks."""
from functools import lru_cache,cache
from math import isqrt
from adjacent79 import stages,rooted
@cache
def reserve(n):
    v=sorted([sum((g//2)%j==0 for j in range(1,1+g//2)) if g%2==0 else 0 for g in range(1,n)]*2,reverse=True)
    return [sum(v[:j])for j in range(n+1)]
@lru_cache(200000)
def private(n,h,w,A,m,E):
    if A<=0:return 0
    o=n-w
    def star(t):return t*(2*n-3-t)//2
    R=star(h)
    if (w+1)**2<4*A:return R+1
    gap=isqrt((w+1)**2-4*A)
    a=(w+2-gap)//2
    fees=reserve(n)
    def bound(t,Z):
        return max(R-star(t)-Z,R-(t*(n-2)+fees[t]+E)//2-Z)
    if m==0:return max(0,bound(o,(w+1)**2//4-A-1-2*(a>=2)))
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
        if 2*d<=n-2:
            best=min(best,bound(o+u,Z-u*d))
        else:
            best=min(best,max(R-star(o+u)-Z+u*d,R-(o*(n-2)+fees[o+u]+E)//2-Z))
        if best<=0:return 0
    return max(0,best)
