"""Price 24 after mandatory ordinary coverage is applied to the sparse exceptions."""
from functools import cache
from hullfee7 import counts,through
from weldtables7 import PRICES

def windows(a,t,z,q):
    if min(a,t)<1:return (0,0)
    dist=max(0,min(a-z//t,t-z//a))
    radius=max(0,min(a-q,t-q,dist))
    return dist,radius
@cache
def line(m,u):
    table=counts(79)
    def outside(x):return table[min(m,x+8)] if x else 0
    return min(table[m],max(outside(i)+outside(u-i)for i in range(u+1)))
@cache
def geometrical(n,h,o,dist):
    table=counts(79)
    total=0
    for d in range(1,(n-1)//6+1):
        def bound(r):
            m=(n+d-r-1)//d
            if 8*d>=dist:return table[m]
            return line(m,m-(n-o)//d)
        v=sorted((bound(r)for r in range(d)),reverse=True)
        total+=min(sum(v),max(sum(v[:3]),v[0]+through()*h))
    return total
@cache
def patterns(n,radius):
    def one(g):
        a=min(17,(radius+g-1)//g)
        b=(n-1)//g+1
        return min(T[min(b,len(T)-1)] for i,T in PRICES.items()if i<=max(6,a))
    return sum(one(g)for g in range(1,n))
def payment(B,X):
    d,r=windows(X.A,X.T,X.G.hz,X.mid)
    return geometrical(B.N,B.H,X.G.hi,d)+patterns(B.N,r)
