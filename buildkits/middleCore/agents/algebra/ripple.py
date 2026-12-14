"""Compress every nontrivial support, including two-point supports."""
from swell import *
import mimosa
@cache
def expanded(n,k,h,t):
    assert k==h==7
    val=meeting(n,k,h,t)
    if t==2:
        rates=trellis.direct(n,2,k,10)
        C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    else:C=lambda q:inside(n,t,q)
    j=2;a=k-2
    return max(val,C(k)+C(k-1)-(k-1)+a*C(a)-a*a*(a+2*j-1)//2)
origin=stitch.price
def reset(B,G,goal,level=2,limit=8,dbg=False):
    val=origin(B,G,goal,level,limit,dbg)
    if val<=goal or B.K!=7 or B.H!=7 or B.branch!=1:return val
    old=stitch.partial,stitch.mass2,stitch.rates
    stitch.partial=expanded
    stitch.mass2=lambda n,k,h:k*(k-1)+1
    stitch.rates=mimosa.distinct
    try:return min(val,lilac.richclip(B,G,goal,level,limit,dbg))
    finally:stitch.partial,stitch.mass2,stitch.rates=old
stitch.price=reset
