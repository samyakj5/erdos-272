"""Rebuild the extra columns of primitive shape prices in figprice."""
from fabric2 import pack,bag,norm,private,audit
from fractions import Fraction
from math import comb
if not __debug__:raise RuntimeError
def charges(K):
    assert K in (5,6)
    L=K-1
    fee={}
    def record(V,q):
        P=norm(V)
        loss=q-private(P)
        if loss>0:
            for Q in (P,tuple(P[-1]-x for x in reversed(P))):
                fee[Q]=max(fee.get(Q,0),loss)
    for y in tuple(-a for a in range(1,L))+tuple(Fraction(2*a+1,2) for a in range(1,L)):
        record(tuple(range(1,L+1))+(y,),comb(L,2))
    L=K-2
    q=7 if K==5 else 14
    for p,Y in audit(L,2,q):
        assert p>=(7 if K==5 else 11)
        record(tuple(range(1,L+1))+tuple(Y),q)
    return fee
def books():
    out={}
    extra=charges(6)
    for K in (6,5):
        if K==5:extra.update(charges(5))
        data=dict(bag(7,9));data.update(extra)
        out[K]=pack(data)
        print(K,out[K],flush=True)
    return out
if __name__=='__main__':
    C=books()
    from figprice import LOW
    assert C==LOW
