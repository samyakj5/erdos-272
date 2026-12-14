"""Narrowed endpoint bounds in the independent and branching grid estimates."""
from blade import *
import narrowed
import reservoir

def shield(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    old=launch(B,G,limit,level,refined,dbg,early)
    if not level or old[0]<=goal:return old
    if G.hi<=12:
        old=min(old,crevice(B,G,level,dbg))
        if old[0]<=goal:return old
    old=min(old,tariff.newer(B,G,goal,level,limit,dbg))
    if old[0]<=goal:return old
    prev=Geometry.near
    Geometry.near=narrowed.inner_near
    try:
        v=min(old,fused(B,G,goal,level,limit,dbg))
        if v[0]<=goal:return v
        return min(v,reservoir.reduced(B,G,goal,level,limit,dbg))
    finally:Geometry.near=prev
verifier.estimate=shield
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
