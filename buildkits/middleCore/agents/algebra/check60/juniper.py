"""A centered shape profile and fewer large common blocks."""
from boxwood import *
import woodbine,acacia,bud2
from functools import cache
old8=woodbine.profile8
def region8(X,mode):
    n=X.B.N;a=min(X.A,X.T);q=X.mid;G=X.G;o=G.hi;z=G.hz
    before=old8(X,mode)
    if mode!=42:return before
    for A,Q,O,Z in ((35,12,24,160),(33,13,26,210),(34,12,24,350),(32,13,26,370),
                    (29,12,30,280),(27,12,33,350),(26,11,36,315)):
        if a>=A and q<=Q and o<=O and z<=Z:
            return min(before,listed(n,A,Q,O,Z,mode))
    return before
woodbine.profile8=region8
oldjun=stitch.price
def branch8(B,G,goal,level=2,limit=8,dbg=False):
    if B.K!=8 or B.H==8 or B.branch!=1:return oldjun(B,G,goal,level,limit,dbg)
    X=Geometry(B,G,level)
    v=region8(X,42)
    saved=stitch.fee
    stitch.fee=lambda n,L:v if L==8 else saved(n,L)
    try:return oldjun(B,G,goal,level,limit,dbg)
    finally:stitch.fee=saved
stitch.price=branch8
@cache
def mass8(n):
    return max((8 if s==1 else 5*s+int(s>=2))+gram(n-3*s,8)for s in range(n//3+1))
acacia.small=mass8
olddense2=bud2.dense2
def rich8(B,X,t,rho,s):
    if rho>0 and B.K==B.H==8:rho+=7
    return olddense2(B,X,t,rho,s)
bud2.dense2=rich8
