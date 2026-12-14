"""Jointly budget repeated and distinct k-members through c."""
from wisteria import *
older=lilac.shorter
@cache
def ranked_hit(n,k,h,a,b):
    assert h>k and h<2*(k-1)-1
    per=(n-2)//(k-2)
    # Outside H have k-1-r positions, r hits. For 1<=r<=k-2, r(k-1-r)>=k-2.
    # At most one r=k-1. Also r(k-r)>=k-1 for the same range including the end.
    overall=min(h*per,h*(n-1-h)//(k-2)+1,h*(n-1-h+per)//(k-1))
    fees=[a*overall+b*(h-1)]
    for M in range(h+1,n-k+2):
        via=1+(n-k+1-M)//(k-2)
        fees.append(a*min(overall,(h-1)*per+via)+b*(M-1))
    return max(fees)
def combined(B,L,U,T,reserve,m=INF):
    if m==INF or B.branch!=1 or B.H==B.K:
        yield from older(B,L,U,T,reserve,m)
        return
    assert m==allmass(B.N,L,B.H) and L==B.K
    R=min(T,inside(B.N,2,B.V))
    for q,v in older(B,L,U,T,reserve,m):
        if L==8:
            extra=14*U+ranked_hit(B.N,L,B.H,10,7) if q==42 else 4*U+ranked_hit(B.N,L,B.H,7,7)
        else:
            assert L==7
            extra=ranked_hit(B.N,L,B.H,11,6)+(5*(R if B.H>8 else T)+16*U if q==42 else 11*U)
        yield q,min(v,q*reserve+stitch.fee(B.N,L)+extra)
lilac.shorter=combined
