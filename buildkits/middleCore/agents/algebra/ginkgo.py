"""When the central interval misses a six-core it contains many close label pairs."""
from redbud import *
@cache
def closepair(n,a,b,q,z,o,m):
    fee=INF
    for r in (q,q-(m-2)//2):
        count=m-2*(q-r)
        if 2*r+1<count or count<2:continue
        gap=2*r//(count-1)
        x=a-r;y=b-r
        if gap<1 or x<=0 or x*y<=z:continue
        D=o+(z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z)))
        fee=min(fee,profile(n,(gap+1)//2,D))
    return fee
@lru_cache(35000)
def nearby(n,a,b,q,z,o,u,rho):
    paid=n-2+trellis.direct(n,2,7)[1]-6
    central=rho+4 if rho>0 else 0
    best=-INF
    for m in range(9,u+1):
        ext=max(2,n-6-m+bud2.freefee(n,2,(n-1)//(m-1)))
        cost=min(0,ext-paid)-central
        if m<=2*q+1:
            fee=closepair(n,a,b,q,z,o,m)
            cost=max(cost,min(-central,fee-paid,ext-paid))
        best=max(best,m+cost)
    return best
def inward(B,X,t,rho,s):
    old=joint(B,X,t,rho,s)
    if t!=2:return old
    n=B.N
    a,b=sorted((X.A,X.T));G=X.G
    p=nearby(n,a,b,X.mid,G.hz,G.hi,min(limit6(X),s),rho)
    fee=max(ordered(n)+p,ordered5(n)+s-(rho+4 if rho>0 else 0))-2*gain(B)+3
    return min(old,fee)
bud2.dense2=inward
