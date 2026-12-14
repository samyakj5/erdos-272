"""Exploit the endpoint and the opposite-side neighbor as separate placements."""
from estuary import *
import poppy
@cache
def adjacent(n,o,z,q,a,t,j):
    # When both positions lie on the same side of the pivot the extreme interval covers them.
    x=min(a-q,((j-2)*(a-q)+1-o+j-2)//(j-1))
    if x<=0:return INF
    same=z//x
    d=(n-1)//(j-1)
    x=a-d;y=t
    if x<=0 or x*y<=z:return INF
    # Distances from pivot sum to one step on opposite sides, so these depths are majorized.
    cross=z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z))
    return o+max(same,cross)+(4 if j==6 else 9)
def refined_progress(B,X):
    n=B.N;o=X.G.hi;z=X.G.hz;q=X.mid;a,t=sorted((X.A,X.T))
    return tuple(min(neighbor(n,o,z,q,a,j),adjacent(n,o,z,q,a,t,j))for j in (6,5))
poppy.progress=refined_progress
