"""Interior/exterior weights at the ratio 3:8."""
from hickory import *
import maple72
BOOK72=[0,0,0,0,0,0,0,0,0,16,40,48,72,100,131,151,185,216,265,301,348,387,433,497,519,559,610,625,668,683,696,696,696,709,711,712,735,741,742,742,742,744]
@cache
def data72():return maple72.charges72()
@cache
def total72(n):return fabric2.price(n,BOOK72)
@cache
def listed72(n,a,q,o,z):return topiary.bill(n,a,q,o,z,data72(),BOOK72,2)
def fee72(X):
    n=X.B.N;a=min(X.A,X.T);q=X.mid;G=X.G;o=G.hi;z=G.hz
    base=total72(n)
    for A,Q,O,Z in ((40,13,18,170),(37,14,18,210),(35,14,18,290),(33,13,21,300),
                    (35,12,24,160),(33,13,26,210),(34,12,24,350),(32,13,26,370),
                    (29,12,30,280),(27,12,33,350),(26,11,36,315)):
        if a>=A and q<=Q and o<=O and z<=Z:
            return min(base,listed72(n,A,Q,O,Z))
    return base
def aldercap(B,G,dbg=False):
    old=bound8(B,G,dbg)
    if B.lower()<8 or B.N!=B.M:return old
    n=B.N
    X=Geometry(B,G,2)
    U=nr.inner_near(X,1)
    I=missing(n-G.lo,G.hz)
    if 2*G.hz>(n-G.lo-1)*(n-G.lo-2):I=comb(n-G.lo,3)
    E=G.hi*quill.cold(n,B.K)+(quill.cold(n,B.V)-quill.cold(n,B.K)if G.hi else 0)
    value=(3*I+8*E+32*U+fee72(X))//72
    if dbg:print('alder',B.N,G.hi,I,E,U,fee72(X),'cap',value,'old',old)
    return min(old,value)
quill.cap=aldercap
if __name__=='__main__':assert BOOK72==maple72.pack(data72())
