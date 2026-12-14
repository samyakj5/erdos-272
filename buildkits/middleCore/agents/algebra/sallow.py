"""Separate repeated six-term cores of size-eight two-label members."""
from ironwood import *
import laurel
@cache
def grouping(n,k,h,t):
    assert k==8
    r=k-int(h>k)
    rates=trellis.direct(n,2,k,10) if t==2 else [inside(n,t,q)-q*(n-2)+comb(q,2) for q in range(11)]
    assert all(b>=a-(k-4)for a,b in zip(rates,rates[1:]))
    C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    fees=[]
    for j in (4,5):
        a=k-j
        for b in range(1,j):
            fees.append(C(h)+(b-1)*C(r)-r*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))+a*C(a)-a*a*(a+2*j-1)//2)
    for j in range(1,5):
        a=6-j
        fees.append(C(h)+(j-1)*C(r)-r*comb(j,2)+a*C(a)-a*a*(a+2*j-1)//2+8*(C(1)-6))
    return max(fees)
@cache
def paired(n,k,h):
    assert k==8
    z=premass(n,8,h)
    clusters=1 if h>8 else n//6
    D=(n-6)//2
    return z+2*(min(3,clusters)*(D-1)+max(0,clusters-3)*7)
acacia.part3=grouping
acacia.small=lambda n:paired(n,8,8)
stitch.partial=lambda n,k,h,t:grouping(n,k,h,t) if k==8 else meeting(n,k,h,t)
stitch.mass2=lambda n,k,h:paired(n,k,h) if k==8 else allmass(n,k,h)
def bysize(B,L,U,T,reserve,m=INF):
    if B.K==8:yield from prelaurel(B,L,U,T,reserve,m)
    else:yield from counted(B,L,U,T,reserve,m)
stitch.rates=bysize
