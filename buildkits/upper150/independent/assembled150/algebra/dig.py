"""Simultaneous estimates on regular intervals and residues of short fringes."""
from atlas import *
import cavity
def proof(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if G.hi<=12 and level:
        v=crevice(B,G,level,dbg)
        if early is not None and v[0]<=early:return v
    return cavity.cavity_estimate(B,G,limit,level,refined,dbg,early)
verifier.estimate=proof
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
