from atlas import *
import arc
def both(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=finish(B,G,limit,level,refined,dbg,early)
    if not level:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//6))//4)
    if old[0]<=goal:return old
    return min(old,arc.arc(B,G,goal,level,limit,dbg))
verifier.estimate=both
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
