"""Combine interior unspanned triples with local weights at exterior terms."""
from crochet import *
import fabric2,compress,blade,toll
from tworoot import missing
from evergreen import inside
from functools import cache
BOOK2=[0,0,0,0,0,0,0,0,0,0,22,44,46,68,90,92,154,154,154,204,234,238,246,250,286,294,294,294,294,294,294,294]
@cache
def surcharge(n):return fabric2.price(n,BOOK2)
@cache
def cold(n,h):
    return inside(n,5,h)
orig=blade.skyline
def cap(B,G,dbg=False):
    n=B.N;L=B.lower()
    if L<8 or n!=B.M:return INF
    X=Geometry(B,G,2)
    U=nr.inner_near(X,1)
    o=G.hi
    I=missing(n-G.lo,G.hz)
    if 2*G.hz>(n-G.lo-1)*(n-G.lo-2):I=comb(n-G.lo,3)
    E=o*cold(n,B.K)+(cold(n,B.V)-cold(n,B.K)if o else 0)
    value=(4*I+11*E+55*U+surcharge(n))//88
    if dbg:print('quill',o,I,E,U,surcharge(n),'result',value)
    return value
def joint(B,G):
    return min(orig(B,G),cap(B,G))
blade.skyline=joint
if __name__=='__main__':
    assert fabric2.pack(compress.shapes())==BOOK2
    print('Checked exterior charges',BOOK2)
