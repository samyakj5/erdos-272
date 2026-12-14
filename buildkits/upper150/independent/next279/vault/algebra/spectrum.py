"""Use the parity projection only after the central witness test."""
from beacon import *
import maskgrid as mg
mg.lensgrid=lantern
mg.flow=shield

def check(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if G.lo==G.hi and G.hi<B.N==B.M and G.la==G.ha and (B.N-G.hi+1-G.la)%2:
        return (B.budget4()+G.minimum(B.N))//4,0,'parity'
    return mg.guarded(B,G,limit,level,refined,dbg,early)

verifier.estimate=check
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
