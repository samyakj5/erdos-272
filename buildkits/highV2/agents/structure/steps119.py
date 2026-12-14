from barrier119 import *
from tworoot import virtual,pool,missing
@cache
def widecap(n,h,k,p,D,w):
    A=m(n)-D
    if A==0:return comb(n,3)-virtual(n)
    debt=lost=0
    for i in range(3,min(w+1,h)):
        span=max(p,int(i<k))
        diff=min(i,w-i+1)-max(0,min(i-span,w-i+1))
        debt+=diff
        lost+=(i-2)*diff
    if m(w)<A+debt:return -10**9
    cost=missing(w,m(w)-A-debt)+lost
    B=max(0,comb(w,3)-cost)
    cut=virtual(n)
    return comb(n,3)-max(cut,B+max(0,cut-min(pool(w),B*7//40)))
@cache
def extra(n,h,k,p,d,D):
    N=n-1
    low=m(n)-D;high=m(n)-d
    F=reserve(n,p)[low]
    if F<=-10**8:return 10**8
    return n+N//4-1+max((x-(u-100)*high-100*F+u-1)//u for u,x in forcase(n,h,p,k))
