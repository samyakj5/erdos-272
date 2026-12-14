"""Control the union through two terms of the common five- or six-point support."""
from rowan import *
import walnut
oldshort=walnut.short_limit
def crowded(B,X):
    value=oldshort(B,X)
    a=min(X.A,X.T);q=X.mid;o=X.G.hi;z=X.G.hz
    if o>=3 and not(2*a>5*(o-2) and a>q+3*((o-1)//2)):return value
    r=min((a-o+3)//2,(3*(a-q)-2*o+6)//5)
    if r<=0:return value
    return min(value,max(16,2*q+1,o+18,o+9+z//r))
walnut.short_limit=crowded
