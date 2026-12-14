from brook import *
import walnut
from walnut import prior

def short_limit(B,X):
    n=B.N
    a=min(X.A,X.T)
    o=X.G.hi
    q=X.mid
    if o==0:return min(n-5,max(16,n-a+6))
    d=max(0,o-1)
    if o<3 or a>q+5*d:
        extra=2*q+1 if o>=3 else 0
        return min(n-5,max(16,n-a+9,extra))
    return n-5

walnut.short_limit=short_limit
