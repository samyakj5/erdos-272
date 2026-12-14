"""Single minimum-length prices, including the larger members at the same price."""
from functools import cache
import fabric2
@cache
def data(L):
    q,p=(21,15)if L==7 else(32,21)
    C={}
    for (K,S,Q),v in fabric2.data().items():
        if K<L:continue
        fee=(p if K==S+1 else q)-fabric2.private(Q)
        if fee>0:C[Q]=fee
    return C
@cache
def table(L):return fabric2.pack(data(L))
@cache
def bill(n,L):return fabric2.price(n,table(L))
if __name__=='__main__':
    for L in (7,8):
        print(L,len(data(L)),table(L))
        print([(n,bill(n,L)) for n in (70,80,90,100)])
