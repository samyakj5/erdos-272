"""A shorter member charged one has the same peeling and chain rate as a full member."""
from safehaven import *
@cache
def bonus5(n,s,q,rho):
    C=lambda b:b*(n-2)-comb(b,2)+trellis.direct(n,2,8)[b]
    central=rho+3 if rho>0 else 0
    base=5*C(8)-80+C(2)-10
    direct=max(base+C(1)-6,max(b*C(8)-8*comb(b,2)+(5-b)*C(8-b)-(8-b)*(10-comb(b,2))+2*C(2)-22 for b in range(1,5)))
    u=-INF
    for m in range(9,s+1):
        term=direct-central
        d=m-(n-5)//2+1
        if d>=2 and m>16:
            term=min(term,base+compulsory_price(n,2,d,6)-(central if d>2*q+1 else 0))
        u=max(u,term+m)
    return u
def levelled(B,X,t,rho,s):
    old=adjusted6(B,X,t,rho,s)
    if t!=2:return old
    n=B.N;a,b=sorted((X.A,X.T));G=X.G
    p=primary(n,a,b,X.mid,G.hz,G.hi,min(limit6(X),s),rho)
    d=trellis.direct(n,2,7)[8]-trellis.direct(n,2,8)[8]
    fee=max(refined6(n)-d+p+int(rho>0),bonus5(n,s,X.mid,rho))-2*gain(B)+3
    return min(old,fee)
def levelled5(B,X,t,rho,s):
    old=levelled(B,X,t,rho,s)
    if t==2:old=min(old,bonus5(B.N,s,X.mid,rho)-2*gain(B)+3)
    return old
bud2.dense2=levelled
poppy.inward=levelled
poppy.split5=levelled5
