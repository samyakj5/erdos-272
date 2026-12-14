"""A representative bound for all k-members, with virtual witnesses on repeated cores."""
from juniper import *
import trellis
prelaurel=stitch.rates
prepartial=stitch.partial
premass=stitch.mass2
@cache
def allmass(n,k,h):
    if h>k:return h*((n-2)//(k-2))
    return premass(n,k,h)
@cache
def virtual(n,k,h,t):
    r=k-int(h>k);C=lambda a:inside(n,t,a)
    caps=[prepartial(n,k,h,t)]
    if h>k:
        j=3;a=k-j
        for b in (1,2):
            caps.append(C(h)+(b-1)*C(r)-r*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))+a*C(a)-a*a*(a+2*j-1)//2)
    for j in range(1,k-2):
        a=k-1-j
        caps.append(C(h)+(j-1)*C(r)-r*comb(j,2)+a*C(a)-a*a*(a+2*j-1)//2+2*(C(1)-(k-1)))
    return max(caps)
def counted(B,L,U,T,reserve,m=INF):
    if m==INF or B.branch!=1:
        yield from prelaurel(B,L,U,T,reserve,m)
        return
    assert L==B.K and B.N==B.M and B.V==B.H
    repeat=(B.N-2)*(3 if B.H==B.K else 1)
    R=min(T,inside(B.N,2,B.V))
    for q,v in prelaurel(B,L,U,T,reserve,m):
        if L==8:
            extra=14*U+10*m+7*repeat if q==42 else 4*U+7*(m+repeat)
        else:
            assert L==7
            extra=11*m+6*repeat+(5*(R if B.H>8 else T)+16*U if q==42 else 11*U)
        yield q,min(v,q*reserve+stitch.fee(B.N,L)+extra)
stitch.rates=counted
stitch.partial=virtual
stitch.mass2=allmass
@cache
def ordered(n):
    rates=trellis.direct(n,2,7)
    assert all(b>=a-3 for a,b in zip(rates,rates[1:]))
    def C(q):return q*(n-2)-comb(q,2)+rates[q]
    vals=[]
    for j in (5,6):
        a=7-j
        for b in range(1,j):
            vals.append(b*C(8)-8*comb(b,2)+(j-b)*C(8-b)-(8-b)*(comb(j,2)-comb(b,2))+a*C(a)-a*a*(a+2*j-1)//2)
    vals.append(5*C(8)-80+C(2)-10+C(1)-6)
    return max(vals)
def payment(B,X,t,rho,s):
    v=rich8(B,X,t,rho,s)
    if t==2 and B.K==B.H==8:
        z=ordered(B.N)+s-2*gain(B)+3
        if rho>0:z-=rho+4
        v=min(v,z)
    return v
bud2.dense2=payment
