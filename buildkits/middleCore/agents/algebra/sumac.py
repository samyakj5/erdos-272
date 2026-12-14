"""Exact residue surcharge and unequal ordinary arms for through-pair savings."""
from hawthorn import *
import lantern
from press import excess
from math import isqrt
from functools import cache
oldbounty=lantern.bounty
@cache
def profile(n,q,D):
    return D+max(excess(n,g)[min(D,n-1-g)]for g in range(1,min(n,2*q+1)))if q else D
def rebated(X):
    n=X.B.N
    if n!=X.B.M or not 80<=n<=119:return oldbounty(X)
    q=X.mid;z=X.G.hz
    a,t=sorted((X.A-q,X.T-q))
    if a<=0 or a*t<=z:return oldbounty(X)
    r=z//a if a*(t-a)>=z else a+t-1-isqrt(4*(a*t-z)-1)
    D=X.G.hi+r
    return max(oldbounty(X),n-X.B.V-X.B.K-profile(n,q,D))
lantern.bounty=rebated
