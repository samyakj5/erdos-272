"""In a common short family all later root classes have size at least eight."""
from seawall import *
@cache
def later(n,j):
    d=[x-y for x,y in zip(trellis.direct(n,2,7),trellis.direct(n,2,8))]
    assert min(d)>=0
    return min((b-1)*d[8]+(j-b)*d[8-b]for b in range(1,j+1))
def later5(n,s,q,rho):
    central=rho+4 if rho>0 else 0
    return max(ordered5(n)+min(16,s)-central,
               five(n,s,q,rho)-later(n,5)+int(rho>0))
def detached(B,X,t,rho,s):
    old=tide(B,X,t,rho,s)
    if t!=2:return old
    n=B.N;a,b=sorted((X.A,X.T));G=X.G
    p=primary(n,a,b,X.mid,G.hz,G.hi,min(limit6(X),s),rho)
    fee=max(ordered(n)+p-later(n,6)+int(rho>0),later5(n,s,X.mid,rho))-2*gain(B)+3
    return min(old,fee)
def detached5(B,X,t,rho,s):
    val=detached(B,X,t,rho,s)
    if t==2:val=min(val,later5(B.N,s,X.mid,rho)-2*gain(B)+3)
    return val
bud2.dense2=detached
poppy.inward=detached
poppy.split5=detached5
