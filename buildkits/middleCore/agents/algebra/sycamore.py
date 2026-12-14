"""Refined interior and exterior charging at the price 96."""
from hazel import *
import quill
from fabric2 import price as gridcost
BOOK96=[0,0,0,0,0,0,0,0,0,22,52,66,96,132,169,197,232,269,326,369,429,445,518,588,588,667,696,727,765,804,817,820,831,845,845,852,852,852,852,852,852,852]
@cache
def extra96(n):return gridcost(n,BOOK96)
def maplecap(B,G,dbg=False):
    n=B.N;L=B.lower()
    if L<8 or n!=B.M:return INF
    X=Geometry(B,G,2)
    U=nr.inner_near(X,1)
    o=G.hi
    I=missing(n-G.lo,G.hz)
    if 2*G.hz>(n-G.lo-1)*(n-G.lo-2):I=comb(n-G.lo,3)
    E=o*quill.cold(n,B.K)+(quill.cold(n,B.V)-quill.cold(n,B.K)if o else 0)
    value=min((4*I+11*E+41*U+extra96(n))//96,(4*I+11*E+33*U+extra3(n))//88)
    if dbg:print('maple',o,I,E,U,extra96(n),'result',value)
    return value
quill.cap=maplecap
if __name__=='__main__':
    import maplebook
    assert maplebook.pack(maplebook.charges96())==BOOK96
    print('Verified maple price',BOOK96)
