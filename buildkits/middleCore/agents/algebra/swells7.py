"""Attach clipped nearest-hit prices to the seven-member cases."""
import waveprices as sq
from ferry7 import *
import ferry7

@cache
def vector(n):
    r=trellis.direct(n,2,7,10)
    return tuple(j*(n-2)-comb(j,2)+r[j]for j in range(8))
prev_alts=windward.alternatives
def billing(B,X):
    for i,c,g,f in prev_alts(B,X):
        if B.K==B.H==7 and B.branch==1 and B.N==B.M:
            G=X.G
            raw=sq.price(vector(B.N),G.hi,G.hz,G.he,X.A,X.T,7,(0,1,7,14,5,3)[i])
            rho=lantern.bounty(X)
            if rho>0:rho+=3
            cut=savings(B.N,7,i,gain(B)-g)[0]
            c=min(c,raw+rho+cut)
        yield i,c,g,f
first=basin7.fast
def faster(B,G,goal,level=2,dbg=False):
    saved=windward.alternatives
    windward.alternatives=billing
    try:return first(B,G,goal,level,dbg)
    finally:windward.alternatives=saved
basin7.fast=faster
