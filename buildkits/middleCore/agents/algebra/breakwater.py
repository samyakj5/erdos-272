"""Pay an extra two incidences on exterior pairs whose remaining interior is regular."""
from bay import *
from math import gcd
import plus
@cache
def fee(n,g):
    best=0
    for grp,bd,sz in plus.ideal_groups(g):
        c=2*bd-sz
        for h,p in grp:
            r=min(4,(n-1-g)//(g//h))
            c+=p*r-plus.rebate(h,2,r)
        best=max(c,best)
    return n-2+best
@cache
def middle(G):
    total=0
    for a in range(1,G):
        for b in range(1,G-a-3):
            # G-b-a+1 >= 5.
            m=max(a,b)
            if m<2:continue
            private=sum(gcd(i,G)<m for i in range(a,G-b+1))
            total+=max(0,4-private)
    return total
@cache
def beyond(g):
    return sum(middle(i)for i in range(7,g+1)if g%i==0)
@cache
def outer(g):
    return sum(4//i for i in (2,3,4)if g%i==0)
@cache
def same_side(n,r):
    return sum((r-g)*(fee(n,g)+outer(g))for g in range(1,r))
@cache
def total(n,o):
    return max(same_side(n,l)+same_side(n,o-l)+
            sum(fee(n,n-1-i-j)+beyond(n-1-i-j)for i in range(l)for j in range(o-l))
            for l in range(o//2+1))
def broken(B,G,U,dbg=False):
    q,_=budgets(B,G)
    d=total(B.N,G.hi)
    v=(5*d+2*q)//20+U
    if dbg:print('outer',d,q,U,v)
    return v
firstbay=rowprice
def both(B,G,U,dbg=False):
    return min(firstbay(B,G,U,dbg),broken(B,G,U,dbg))
import bay
bay.rowprice=both
