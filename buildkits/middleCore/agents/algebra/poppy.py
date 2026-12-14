"""Witness-neighbor bounds for individual dense profiles."""
from mimosa import *
import linden
@cache
def neighbor(n,o,z,q,a,j):
    # When P meets I, pick an adjacent position in P towards the pivot,
    # except from an end of P, where the board bounds the further span.
    lim=max(q,(n-1)//(j-1),(n-a+(j-2)*q)//(j-1))
    x=a-lim;y=a-q
    if x<=0 or x*y<=z:return INF
    t=z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z))
    return o+t+(4 if j==6 else 9)
def progress(B,X):
    n=B.N;o=X.G.hi;z=X.G.hz;q=X.mid;a=min(X.A,X.T)
    return neighbor(n,o,z,q,a,6),neighbor(n,o,z,q,a,5)
@cache
def restricted5(n,v,s,x,y):
    return min(s,max(16,y,v+x))
def tighter(B,X):
    u=crowded2(B,X)
    x,y=progress(B,X)
    return max(min(u,max(2*X.mid+1,x)),restricted5(B.N,2*X.mid+1,u,x,y))
def split5(B,X,t,rho,s):
    val=inward(B,X,t,rho,s)
    if t==2:val=min(val,ordered5(B.N)+s-(rho+4 if rho>0 else 0)-2*gain(B)+3)
    return val
def profile_sep(B,X,L,W,upper,given,goal,dbg=False):
    val=hazel.credit(B,X,L,W,upper,given,goal,dbg)
    if val<=goal or given or L!=8:return val
    x,y=progress(B,X)
    lo=min(walnut.short_limit(B,X),max(2*X.mid+1,x))
    hi=restricted5(B.N,2*X.mid+1,walnut.short_limit(B,X),x,y)
    if max(lo,hi)<=lo:return val
    prior=walnut.short_limit
    try:
        bud2.dense2=split5
        walnut.short_limit=lambda b,Z:hi
        top=hazel.credit(B,X,L,W,upper,given,goal,dbg)
        if top>goal:return val
        bud2.dense2=inward
        walnut.short_limit=lambda b,Z:lo
        bot=hazel.credit(B,X,L,W,upper,given,goal,dbg)
        return min(val,max(bot,top))
    finally:
        bud2.dense2=inward
        walnut.short_limit=prior
walnut.short_limit=tighter
walnut.separated=profile_sep
walnut.prior.short_split=profile_sep
