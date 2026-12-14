"""Private positions outside the only possible common residue grid of a pair class."""
import ironwood
from math import gcd
from functools import cache,lru_cache
@cache
def hull(n,d,q):
    # Largest divisor of d coprime to q.
    a=d
    while gcd(a,q)>1:a//=gcd(a,q)
    return 1+(n-1)//(d*q//a)
@lru_cache(14000)
def bottom(n,L,j,d,m,t):
    assert 2<=d<=9 and 1<=t<=4
    B=[]
    for D,rem,items in ironwood.fk.pre(n,L,j,d,m):
        v=items[:]
        for i in range(0,len(v),5):
            q=v[i+3]//d
            available=v[i]-ironwood.fk.fee(n,d,q)+2
            b=hull(n,d,q)
            if d!=6 or gcd(q,6)>1:
                v[i]=max(0,available-L+t)
            if b<L:
                v[i]=min(v[i],t*max(0,(available-b)//(L-b)))
        B.append((D,rem,v))
    return B
ironwood.adjusted=bottom
