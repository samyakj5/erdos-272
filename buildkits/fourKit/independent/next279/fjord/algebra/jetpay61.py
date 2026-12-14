"""Price a partner list with a compulsory ordinary interval in any one class."""
from functools import cache
from math import gcd, isqrt
from lattice58 import cart
@cache
def tolls(g):
    D,nu,_=next(q for q in cart(g)if len(q[0])==sum(g%j==0 for j in range(1,g+1)))
    return tuple((h,g//h,b)for h,b in nu.items())
@cache
def exposure(g,l,t,free):
    # l ordinary positions from one anchor to that end of the interval, and free positions beyond.
    v=0
    for h,d,p in tolls(g):
        i=l//d
        u=min(t,(l+free)//d-i)
        v+=p*u-sum(gcd(i+j,h)==1 for j in range(1,u+1))
    return v
@cache
def schedule(n,t):
    A=[10**6]*(n+1)
    for m in range(n,1,-1):
        free=n-m
        base=0
        for g in range(1,m):
            w=m-g-1
            for l in range(w//2+1):
                r=w-l
                if exposure(g,l,t,free)+exposure(g,r,t,free)<=base:continue
                base=max(base,max(exposure(g,l,t,i)+exposure(g,r,t,free-i)for i in range(free+1)))
        A[m]=free+base
        if m<n:A[m]=max(A[m],A[m+1])
    return tuple(A)
@cache
def windows(n,o,a,c):
    # Union width w. Left and right truncations of the union are i,j.
    # Each i,j<a gives a possible interval through the common pivot.
    w=n-o
    off=[];on=[]
    for i in range(max(0,a)):
        for j in range(a):
            if i+j>w-3:continue
            if i>c:off.append(w-i-j)
            if i<=c-o and j<=w-1-c:on.append(w-i-j)
    return sorted(off,reverse=True),sorted(on,reverse=True)
def forced(n,o,a,c,z,e):
    off,on=windows(n,o,a,c)
    # Off-c, an actual interval. Through c, a covered interval suffices.
    x=off[z+e] if z+e<len(off)else 0
    y=on[z] if z<len(on)else 0
    if c>=o and c<=n-1-o:y=max(y,a)
    return x,y
def column(n,r,F,t,m):
    if m<=1:return 0
    return max(0,F[r]-F[r-1]+(r-1)-schedule(n,t)[m])
def middle(n,F,t,m):
    if m<=1:return 0
    return min(column(n,r,F,t,m)for r in range(1,4))
if __name__=='__main__':
 for n in (61,65):
    for t in (1,2):
        print(n,t,schedule(n,t)[15::5],flush=True)
