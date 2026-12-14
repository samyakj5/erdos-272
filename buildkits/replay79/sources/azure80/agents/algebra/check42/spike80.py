"""Sharper prices for lists with a single common endpoint.
Overlay beside vine80, for j=1 and k=h=6, on exact arms only.
"""
from functools import lru_cache
from math import comb
import cape80 as C

@lru_cache(150000)
def vertex(n,K,t,x,direction,mask):
    return max((sum(w for g,w in row)
          for row in C.local(n,K,t,x,mask,direction)),default=0)

@lru_cache(50000)
def spike(n,K,t,m,o,z,A):
    left,right=C.arms(n,K,t,m,o,z,A)
    # All shifts of the ordinary union; omitted first endpoint count o-start.
    return max(
        vertex(n,K,t,x,False,left[start+x] & ((2<<x)-1))+
        vertex(n,K,t,x,True,right[start+x] & ((2<<(n-1-x))-1))
        for start in range(o+1) for x in range(n))

bare_wallet=C.wallet
@lru_cache(100000)
def sharp_wallet(n,k,h,L,t,o,z,s,rows,rebate,A,B):
    R,O,old=bare_wallet(n,k,h,L,t,o,z,s,rows,rebate,A,B)
    if not (k==h==L==6 and t==2 and o<=24 and min(A,B)>0 and A+B+o==n+1 and rebate==0):
        return R,O,old
    # Explicitly gated by caller to branch=1. No paired/averaged comparisons.
    F=C.rates(n,L,t)
    rounded=8*((z+7)//8)
    def price(x,y,i):
        if not x*y:return 0
        f=C.cross(n,L,t,o,z,s,i,x,y)
        base=x*y*(n-L+t-i)-y*comb(x,2)-x*comb(y,2)
        m=n-L+t-i-x-y+2
        if x+y>=5:f=min(f,base+C.costs2(n,L,t,m,o,rounded,A)[x+y]//256)
        if min(x,y)==1:f=min(f,base+spike(n,L,t,m,o,rounded,A))
        return f
    def edge(x,y,i):
        if not x*y:return C.INF
        if x==y==1:return price(1,1,i)
        return min(F[x]-F[x-1]+x-1,F[y]-F[y-1]+y-1,n-L+t)-i
    # For h=k any central common point may be first.
    first=price(1,h,0)
    marg=min(F[h]-F[h-1]+h-1,n-L+t)
    def bill(u,v,j,sv,b):
        if not b:b=j
        offset=sum(price(1,k,i) for i in range(1,b))
        offset+=price(j-b,k-b,b)+price(u-j,v-j,j)-t*sv
        return offset,min(marg,edge(j-b,k-b,b),edge(u-j,v-j,j))
    choices=[bill(*r) for r in rows]
    top=max(v for v,b in choices)
    return first,top,min(b+top-v for v,b in choices)

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    import stem80
    assert B.N==B.M and B.K==B.U==B.H==B.V==6 and not B.pair and B.branch==1
    prior=C.wallet
    try:
        C.wallet=sharp_wallet
        return stem80.gates(B,G,limit,level,refined,dbg,early)
    finally:C.wallet=prior
