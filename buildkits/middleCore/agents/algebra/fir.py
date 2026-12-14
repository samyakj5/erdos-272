"""Use the size-nine rate before the parity split, and the spacing bound inside each case."""
from spruce import *
import blade,spruce

def lean(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    assert B.K==8 and B.N==B.M and not B.through
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    if not level:return spectrum.check(B,G,limit,level,refined,dbg,early)
    if G.lo==G.hi and G.hi<B.N and G.la==G.ha and (B.N-G.hi+1-G.la)%2:
        return early,0,'parity'
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    restore=Geometry.near
    Geometry.near=nr.inner_near
    try:
        if B.branch==2:
            gross=allowance(B,Geometry(B,G,level),0)
            cap=4*((gross-tariff.baseline(B,9,48,[]))//48+2)+1
            candidate=(cap+B.budget4())//4+1
            if candidate<=goal:return candidate,48,'fir'
        else:candidate=INF
        raw=blade.skyline(B,G)
        if raw<=goal:return raw,0,'spacing'
        a=enhanced(B,G,goal,level,limit,dbg,raw=raw)
        best=min(candidate,a[0])
        if best<=goal:return best,48,'spruce'
    finally:Geometry.near=restore
    return min((best,48,'spruce'),spectrum.check(B,G,limit,level,refined,dbg,early))

verifier.estimate=lean
