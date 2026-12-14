"""Use a common private-triple rate at all larger sizes, color just relevant losses."""
from ginkgo import *
import fee32,lilac,sallow
previous_rates=prelaurel
@cache
def hybrid(n):
    C=dict(fee32.data(7))
    C.update(fee32.data(8))
    return fabric2.price(n,hybridbook())
@cache
def hybridbook():
    C=dict(fee32.data(7));C.update(fee32.data(8))
    return fabric2.pack(C)
def equalized(B,L,U,T,reserve,m=INF):
    n=B.N;k=B.K
    if L not in (7,8):
        yield from previous_rates(B,L,U,T,reserve,m)
        return
    a=21 if L==7 else 32
    b=15 if L==7 else 21
    s=reserve;u=0
    if B.branch==1 and reserve==gain(B):
        d=max(0,gain(B)-shortreserve(n,k))
        s-=d;u=max(0,n-2-d)
    for q,v in previous_rates(B,L,U,T,reserve,m):
        assert q in (42,32)
        w=((q-a)*T+(q+a-2*b)*U+1)//2+fee32.bill(n,L)
        if L==7 and B.H>L:
            R=min(T,inside(n,2,B.V))
            w=min(w,((q-32)*T+11*R+(q-9)*U+1)//2+hybrid(n))
        yield q,min(v,q*s-u+w)
lilac.prelaurel=equalized
sallow.prelaurel=equalized
