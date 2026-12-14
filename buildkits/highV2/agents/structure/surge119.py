"""Shorter cumulative bounds on one- and two-label charges."""
from functools import lru_cache
def spans(b,L,price,two):
    m=max(0,b-L-1)
    length=L-1-int(two)
    rounds=(m+length-1)//length
    last=0;total=0
    for a in range(1,L-1):
        count=2*min(m,(a+1)*rounds)
        total+=(count-last)*price[a]
        last=count
    return total
@lru_cache(10000)
def charge(n,D,h):
    # Use after imports from over119 or gate119.
    from age import totalprice,QNEW
    import sys
    root=sys.modules[totalprice.__module__]
    assert 14<=h and root.QNEW is QNEW
    sole,hub,mix=root.tables(h)
    point=root.point
    k=h;l=k-2;U=point.U;total=0
    for d in range(1,(n-1)//(l-1)+1):
        B=point.bnd(n,d)
        v=(B-3)//(l-3)
        def fee(p,L,one):
            return min(point.local(n,D,d,L,p,one),spans(B,L,p,not one))
        cost=fee(hub,l,False)
        if d>=2:
            leaf=fee(mix,l,False)
            cost+=max(leaf,(d-1)*v*mix[1])
            if d>=3:cost=max(cost,3*leaf)
        total+=cost+2*U*fee(sole,l+1,True)
    return (total+2*U-1)//(2*U)+root.halfprice(n,k)
if __name__=='__main__':
    from over119 import *
    from surge119 import charge as improved
    for h in range(14,42):
        n=80;D=m(n)
        print(h,charge(n,D,h),improved(n,D,h))
@lru_cache(10000)
def sole(n,D,h):
    from age import totalprice,QNEW,triple
    import sys
    from math import comb
    root=sys.modules[totalprice.__module__]
    assert 20<=h and triple(2)[h][2]>=comb(h-1,2)
    price=root.tables(h)[0]
    point=root.point
    L=h-1;total=0
    for d in range(1,(n-1)//(L-1)+1):
        B=point.bnd(n,d)
        total+=min(point.local(n,D,d,L,price,True),spans(B,L,price,False))
        if d%2==0:
            grid=point.bnd(n,d//2)
            total+=sum(max(0,grid-2*(2*i-1))for i in range(1,L//2+1))+grid
    return total
