"""Ordered locations on the exterior, using full minimum size."""
from boathouse import *
from itertools import accumulate
@cache
def localprice(n,k,x,t,j):
    r=towline.prices(n,t,k,10,min(x,n-1-x))[j]
    return j*(n-2)-comb(j,2)+r
@cache
def outertotal(n,k,h,t,o):
    if o<=0:return 0
    prices=[localprice(n,k,x,t,k) for x in range(o)]
    diff=[localprice(n,k,x,t,h)-prices[x] for x in range(o)] if h>k else [0]*o
    sums=list(accumulate(prices,initial=0))
    adds=list(accumulate(diff,max,initial=0))
    return max(sums[i]+sums[o-i]+adds[o-i]for i in range(o//2+1))
def ties(B,G,U,dbg=False):
    old=third(B,G,U,dbg)
    n=B.N;o=G.hi
    if o>n//3:return old
    E=outertotal(n,B.K,B.H,3,o)
    Q=tip(B,G);F=doubles(n) if B.K==7 else 0
    bound=(E+Q+3*U+F)//6
    if dbg:print('ties',E,Q,U,F,bound)
    return min(bound,old)
bay.rowprice=ties
