"""Use common compulsory AP in the missing-core class."""
from sandbar import *
import ginkgo
@cache
def factors(g):
    v=0
    for p in range(2,g+1):
        if g%p==0:
            v+=1
            while g%p==0:g//=p
    return v
@cache
def core_ext(n,t,m,j):
    gap=(n-1)//(m-1)
    fees=max(t*max(map(factors,range(1,gap+1))),bud2.freefee(n,t,gap)-(m-1))
    return max(t,n-j-m+fees)
@lru_cache(35000)
def primary(n,a,b,q,z,o,u,rho):
    paid=n-2+trellis.direct(n,2,7)[1]-6
    central=rho+4 if rho>0 else 0
    best=-INF
    for m in range(9,u+1):
        ext=core_ext(n,2,m,6)
        cost=min(0,ext-paid)-central
        if m<=2*q+1:
            fee=closepair(n,a,b,q,z,o,m)
            cost=max(cost,min(-central,fee-paid,ext-paid))
        best=max(best,m+cost)
    return best
ginkgo.nearby=primary
