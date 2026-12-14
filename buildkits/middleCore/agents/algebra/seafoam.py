"""Sharpen the common ordinary coverage toll using actual exterior offsets."""
from functools import cache
from math import gcd
from press import widthc
@cache
def premium(n,g):
    partial=[0]
    for i in range(1,n-g):
        partial.append(partial[-1]+widthc(gcd(g,i)))
    u=n-1-g
    a=[max(partial[i+j]-partial[i]for i in range(u-j+1)) for j in range(u+1)]
    return [j+max(a[k]+a[j-k]for k in range(j+1)) for j in range(u+1)]
@cache
def reach(n,v,d):
    return max((premium(n,g)[min(n-1-g,v)]for g in range(1,min(n-1,d)+1)),default=0)
def central(X):
    n=X.B.M;v=X.B.V;k=X.B.K
    q=X.mid;a=min(X.A,X.T)-q;z=X.G.hz
    if a<=0 or z>=a*a:return 0
    r=z//a
    R=max(t for t in range(2*r+1)if t*a-t*t//4<=z)
    return max(0,n-v-k-reach(n,X.G.hi+R,2*q))
