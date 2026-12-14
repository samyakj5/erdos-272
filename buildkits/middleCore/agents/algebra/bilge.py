"""A covered interval cell selected by an upper bound for its entire pair charge."""
from quaywall import *
import lantern
from press import excess
@cache
def radius(a,b,e,z):
    for q in range(isqrt(e),min(a,b)):
        u=(a-q-1)*(b-q-1)
        m=(q+1)**2-e
        if u+m+ceilroot(4*u*m)>z:return q
    return INF
oldgeometry=Geometry.__init__
def primed(X,B,G,level=2):
    oldgeometry(X,B,G,level)
    X.mid=min(X.mid,radius(X.A,X.T,G.he,G.hz))
Geometry.__init__=primed
@cache
def priced_interval(n,a,b,e,z,o,q):
    if q>18 or q>=min(a,b):return INF
    costs=[]
    for i in range(q+1):
        for j in range(q+1):
            x,y=sorted((a-i,b-j))
            if x*y<=z:continue
            d=o+(z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z)))
            costs.append(d+max((excess(n,g)[min(d,n-1-g)]for g in range(1,i+j+1)),default=0))
    if len(costs)<=e:return INF
    costs.sort()
    return costs[e]
prevbounty=lantern.bounty
def priority(X):
    old=prevbounty(X)
    B=X.B;G=X.G
    if B.K!=8 or B.H!=8 or B.branch!=1:return old
    price=priced_interval(B.N,X.A,X.T,G.he,G.hz,G.hi,X.mid)
    return max(old,B.N-B.V-B.K-price)
lantern.bounty=priority
