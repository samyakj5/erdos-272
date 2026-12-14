"""Use whole compulsory subdivisions in the missing-class cost."""
from marina import *
import shoal
@cache
def compulsory_price(n,t,m,j):
    gap=(n-1)//(m-1)
    fee=0
    for g in range(1,gap+1):
        for grp,bd,sz in plus.ideal_groups(g):
            c=bd*t-(m-1)*sz
            for h,p in grp:
                c+=p*min(2*t,(n-1-g)//(g//h))
            fee=max(fee,c)
    return min(core_ext(n,t,m,j),max(t,n-j-m+fee))
shoal.core_ext=compulsory_price
@cache
def five(n,s,q,rho):
    central=rho+4 if rho>0 else 0
    high=(n-5)//2
    C=lambda b:b*(n-2)-comb(b,2)+trellis.direct(n,2,7)[b]
    base=5*C(8)-80+C(2)-10
    u=-INF
    for m in range(9,s+1):
        term=ordered5(n)-central
        # At most two labels have degree greater than one.
        d=m-high+1
        if d>=2 and m>16:
            ext=compulsory_price(n,2,d,6)
            term=min(term,base+ext-(central if d>2*q+1 else 0))
        u=max(u,term+m)
    return u
def tide(B,X,t,rho,s):
    old=inward(B,X,t,rho,s)
    if t!=2:return old
    n=B.N;a,b=sorted((X.A,X.T));G=X.G
    p=primary(n,a,b,X.mid,G.hz,G.hi,min(limit6(X),s),rho)
    fee=max(ordered(n)+p,five(n,s,X.mid,rho))-2*gain(B)+3
    return min(old,fee)
def subtide(B,X,t,rho,s):
    val=tide(B,X,t,rho,s)
    if t==2:val=min(val,five(B.N,s,X.mid,rho)-2*gain(B)+3)
    return val
bud2.dense2=tide
poppy.inward=tide
poppy.split5=subtide
