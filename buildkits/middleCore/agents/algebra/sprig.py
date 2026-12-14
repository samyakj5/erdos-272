"""Take both disjunctions with and without one-label representatives."""
from sallow import *
def either(B,G,goal,level=2,limit=8,dbg=False):
    primary=richclip(B,G,goal,level,limit,dbg)
    if B.K!=8 or B.branch!=1 or primary<=goal:return primary
    old=(acacia.part3,acacia.small,stitch.partial,stitch.mass2,stitch.rates)
    acacia.part3,acacia.small,stitch.partial,stitch.mass2,stitch.rates=meeting,mass8,meeting,allmass,counted
    try:return min(primary,richclip(B,G,goal,level,limit,dbg))
    finally:acacia.part3,acacia.small,stitch.partial,stitch.mass2,stitch.rates=old
stitch.price=either
