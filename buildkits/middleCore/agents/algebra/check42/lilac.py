"""Combined one- and two-label groupings with the number of surplus extensions."""
from sprig import *
@cache
def fullsize(n,k,h):
    rates=trellis.direct(n,2,k,10)
    r=k-int(h>k)
    C=lambda x:x*(n-2)-comb(x,2)+rates[x]
    def term(j,u,v):
        a=u-j;b=v-j
        return C(h)+(j-1)*C(r)-r*comb(j,2)+min(a*C(b)-b*a*(a+2*j-1)//2,b*C(a)-a*b*(b+2*j-1)//2)
    return max(max(term(j,k,k)for j in range(2,k-1)),max(term(j,k-1,k)for j in range(1,k-1)))
def shorter(B,L,U,T,reserve,m=INF):
    if B.branch==1 and reserve<=B.K:T=min(T,fullsize(B.N,B.K,B.H))
    if m==INF or B.branch!=1:
        yield from prelaurel(B,L,U,T,reserve,m)
        return
    assert L==B.K and B.N==B.M and B.V==B.H and (B.N>=7*L+2 or (B.N>=42 and L==7))
    repeat=B.N-(B.K if B.H>B.K else 2)
    R=min(T,inside(B.N,2,B.V))
    for q,v in prelaurel(B,L,U,T,reserve,m):
        if L==8:
            extra=14*U+10*m+7*repeat if q==42 else 4*U+7*(m+repeat)
        else:
            assert L==7
            extra=11*m+6*repeat+(5*(R if B.H>8 else T)+16*U if q==42 else 11*U)
        yield q,min(v,q*reserve+stitch.fee(B.N,L)+extra)
def enriched(B,G,goal,level=2,limit=8,dbg=False):
    prev=(acacia.part3,acacia.small,stitch.partial,stitch.mass2,stitch.rates)
    acacia.part3,acacia.small,stitch.partial,stitch.mass2,stitch.rates=meeting,mass8,meeting,allmass,shorter
    try:primary=richclip(B,G,goal,level,limit,dbg)
    finally:acacia.part3,acacia.small,stitch.partial,stitch.mass2,stitch.rates=prev
    if B.K!=8 or B.branch!=1 or primary<=goal:return primary
    return min(primary,richclip(B,G,goal,level,limit,dbg))
stitch.price=enriched
