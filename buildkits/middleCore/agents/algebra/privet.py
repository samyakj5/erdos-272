"""Historical entry point. Replays use the corrected Scrub bound."""
from poppy import *
import crochet
prior_single=crochet.single
def scarce(n,left,right,o,z,e,d,L,W,w):
    prev=prior_single(n,left,right,o,z,e,d,L,W,w)
    b=(n+d-1)//d
    if d<2 or b>2*L-2 or (b==2*L-2 and d%2==0):return prev
    u=min(d,n-(L-1)*d)
    r=L-int(n//d<=L)
    if u>=2:r=min(r,max(3,min(6,u-1)))
    return min(prev,max(3*b,n-r))
crochet.single=scarce
