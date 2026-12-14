"""Ordinary interval through a five-core neighbor of a repeatable hit."""
from jetsam import *
import poppy
@cache
def profile5(n,o,z,q,a,t):
    x=min(neighbor(n,o,z,q,a,6),adjacent(n,o,z,q,a,t,6))
    y=min(neighbor(n,o,z,q,a,5),adjacent(n,o,z,q,a,t,5))
    r=(3*(a-q)+2-2*o+4)//5
    other=min(2*q+1+x,max(2*q+1,o+9+z//r)) if r>0 else 2*q+1+x
    return x,max(16,y,other)
def full_progress(B,X):
    n=B.N;o=X.G.hi;z=X.G.hz;q=X.mid;a,t=sorted((X.A,X.T))
    return profile5(n,o,z,q,a,t)
def combined_limit(n,v,s,x,y):
    return min(s,y)
poppy.progress=full_progress
poppy.restricted5=combined_limit
