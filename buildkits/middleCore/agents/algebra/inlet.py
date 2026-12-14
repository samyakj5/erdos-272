"""Use the improved prices before maximizing over partial-witness anchors."""
from bollard import *
import woodbine,sallow
@cache
def refined6(n):
    P=lambda r:r*(n-2)-comb(r,2)+trellis.direct(n,2,7)[r]
    C=lambda r:r*(n-2)-comb(r,2)+trellis.direct(n,2,8)[r]
    return max(P(8)+(b-1)*C(8)-8*comb(b,2)+(6-b)*C(8-b)-(8-b)*(15-comb(b,2))+P(1)-6 for b in range(1,6))
def adjusted6(B,X,t,rho,s):
    old=detached(B,X,t,rho,s)
    if t!=2:return old
    n=B.N;a,b=sorted((X.A,X.T));G=X.G
    p=primary(n,a,b,X.mid,G.hz,G.hi,min(limit6(X),s),rho)
    fee=max(refined6(n)+p+int(rho>0),later5(n,s,X.mid,rho))-2*gain(B)+3
    return min(old,fee)
bud2.dense2=adjusted6
poppy.inward=adjusted6
@cache
def shortgroup(n):
    C=lambda r:r*(n-2)-comb(r,2)+trellis.direct(n,2,8,10)[r]
    def price(j,u,b,w):
        r=u-j;s=8-j
        rem=min(r*C(s)-s*(r*j+comb(r,2)),s*C(r)-r*(s*j+comb(s,2)))
        return b*C(8)-8*comb(b,2)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))+rem
    terms=[price(j,8,b,7)for j in (4,5) for b in range(j)]
    terms.extend(price(j,7,b,8) for j in (4,5,6)for b in range(1,j))
    for j in range(1,5):
        a=6-j
        terms.append(j*C(8)-8*comb(j,2)+a*C(a)-a*a*(a+2*j-1)//2+4*C(2)-52)
    return max(terms)
import inletcost
inletcost.shortgroup=shortgroup
