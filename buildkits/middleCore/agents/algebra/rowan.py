"""Count core residues by available starts as well as by the avoiding row."""
from mulberry import *
import crochet
def residues(n,d,L,H,j,v,a,C,s,o,z,e,mid,b):
    full,hub,clear=sector(n,d,L,H,j,v,a,C,s,o,z,e,mid,b)
    if v==1 and d>=2:
        u=min(d,n-(L-1)*d)
        # Star or triangle. If no centre exists, the leaf label is paid once.
        many=min(H-1,max(0,u-1))
        if S.bnd(n,d)<L+2:
            # No on-grid label. If all leaves, the first retained leaf pays one.
            # If a hub exists, y cannot be one of its labels.
            many=min(many,max(0,u-1))
        full=min(full,max(3,many))
    return full,hub,clear
crochet.fee2=residues
