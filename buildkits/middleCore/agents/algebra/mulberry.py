"""A leaf in the residue star paid from an existing first slot."""
from acacia import *
import crochet,stitch
def sector(n,d,L,H,j,v,a,C,s,o,z,e,mid,b):
    full,hub,clear=fee2(n,d,L,H,j,v,a,C,s,o,z,e,mid,b)
    if v==1 and j<=1 and H>=5 and d>H and full==H:
        full-=1
    return full,hub,clear
crochet.fee2=sector
oldrates=stitch.rates
def bonus(B,L,U,T,reserve,m=INF):
    if B.branch==1 and B.K==8 and B.H>8 and reserve==gain(B):
        # Every shorter crooked member uses a clipped unit through c.
        for q,v in oldrates(B,L,U,T,reserve,m):
            yield q,v-((q-32)*(B.N-2))//2
    else:yield from oldrates(B,L,U,T,reserve,m)
stitch.rates=bonus
