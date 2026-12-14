from vine import *
import plumshape,quill
from fabric2 import price as gridcost
from functools import cache
BOOK3=[0,0,0,0,0,0,0,0,0,22,44,66,88,116,145,153,167,208,219,235,272,290,308,349,357,367,377,377,381,381,381,384]
@cache
def extra3(n):return gridcost(n,BOOK3)
def plumcap(B,G,dbg=False):
    n=B.N;L=B.lower()
    if L<8 or n!=B.M:return INF
    X=Geometry(B,G,2)
    U=nr.inner_near(X,1)
    o=G.hi
    I=missing(n-G.lo,G.hz)
    if 2*G.hz>(n-G.lo-1)*(n-G.lo-2):I=comb(n-G.lo,3)
    E=o*quill.cold(n,B.K)+(quill.cold(n,B.V)-quill.cold(n,B.K)if o else 0)
    value=(4*I+11*E+33*U+extra3(n))//88
    if dbg:print('plum',o,I,E,U,extra3(n),'result',value)
    return value
quill.cap=plumcap
if __name__=='__main__':
    assert plumshape.pack(plumshape.charges())==BOOK3
    print('Confirmed interior charges',BOOK3)
