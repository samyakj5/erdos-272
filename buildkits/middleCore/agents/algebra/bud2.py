"""Large overlaps force many compulsory labels away from the common core."""
from bud import *
import bud, toll
@cache
def freefee(n,t,g):
    fees=[]
    for h in range(1,g+1):
        for grp,bd,sz in toll.groups(h):
            q=bd*t
            for d,U in grp:
                p=sum(len(pr)==1 and u//d==pr[0]for u,_,pr in U)
                q+=p*min(2*t,(n-1-h)//(h//d))
            fees.append(q)
    return max(fees)

@cache
def upper6(n,t,s,rho,mid):
    j=6
    C=lambda b:inside(n,t,b)
    base=pieces(n,t)[0]-(C(1)-j)
    top=-INF
    for m in range(9,s+1):
        near=min(C(1)-j,max(t,n-j-m+freefee(n,t,(n-1)//(m-1))))
        # If m>2*mid+1, every central interval of this radius hits A.
        payment=max(0,rho-(C(1)-j-near)) if m<=2*mid+1 else rho
        value=base+near-payment+(t-1)*m
        top=max(top,value)
    return top
def dense2(B,X,t,rho,s):
    n=B.N
    j=5;C=lambda b:inside(n,t,b)
    fifth=j*C(8)-8*comb(j,2)+C(2)-2*j+C(1)-j-1
    v=max(pieces(n,t)[1],fifth)+(t-1)*s-rho
    return max(upper6(n,t,s,rho,X.mid),v)-t*gain(B)+3
bud.densecost=dense2
