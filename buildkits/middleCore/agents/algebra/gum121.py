"""Force the regular loss for short rows whose minimum pairwise overlap is five."""
from gum import *
from twin import shortgain
import cedar
old_improve=cedar.improve
ordinary_subtract=ar.subtract

@cache
def other_short(B,t):
    n=B.N;k=B.K
    assert k==8==B.H==B.V and not B.through
    def val(j,u,v):return rawcover(n,k,k,k,t,j,u,v)
    terms=[val(j,k-3,k)for j in range(1,k-3)]
    terms += [val(j,k-2,k-1)for j in range(2,k-2)]
    terms += [val(j,k-1,k-1)-t*shortgain(B)for j in range(2,k-3)]
    return max(terms)
def short_split(B,X,L,W,upper,given,goal,dbg=False):
    if given or L!=8 or upper<=goal:return ordinary_subtract(B,X,L,W,upper,given,goal,dbg)
    assert B.K==B.U==B.H==B.V==8 and B.branch==1 and not B.through
    rho=lantern.bounty(X)
    bound=min(upper,min((other_short(B,t)-(B.N-2)-rho+w)//t for t,w in enumerate(W,1)))
    one=ordinary_subtract(B,X,L,W,bound,0,goal,dbg)
    strong=gain(B)-(B.N-2)-3
    two=ordinary_subtract(B,X,L,W,upper,strong,goal,dbg)
    if dbg:print('short split',bound-goal,strong,one-goal,two-goal)
    return max(one,two)

def refined(B,G,goal,level=2,limit=8,dbg=False):
    if B.H!=8 or B.V!=8:return old_improve(B,G,goal,level,limit,dbg)
    prev=ar.subtract
    ar.subtract=short_split
    try:return old_improve(B,G,goal,level,limit,dbg)
    finally:ar.subtract=prev
cedar.improve=refined
