"""Apply the size-specific cost separately at each shorter-member configuration."""
from alder import *
oldlittle=stitch.little
@cache
def absolute(B):
    n=B.N;k=B.K;h=B.H;r=k-int(h>k)
    d=max(0,gain(B)-shortreserve(n,k))
    strong=gain(B)-(n-2)-3
    def C(q,L=k):
        return q*(n-2)-comb(q,2)+trellis.direct(n,2,L,10)[q]
    def bounds(j,u,v,L=k):
        a=u-j;b=v-j
        return C(h,L)+(j-1)*C(r,L)-r*comb(j,2)+min(a*C(b,L)-b*a*(a+2*j-1)//2,b*C(a,L)-a*b*(b+2*j-1)//2)
    terms=[bounds(j,k-3,k)-2*d for j in range(1,k-3)]
    terms.extend(bounds(j,k-2,k-1)-2*d for j in range(2,k-2))
    terms.extend(bounds(j,k-1,k-1,k-1)-(n-2)-2*(strong if j==k-3 else shortgain(B)) for j in range(2,k-2))
    j=k-2;L=k-1
    terms.extend(C(h,L)+(b-1)*C(r,L)-r*comb(b,2)+(j-b)*C(k-b,L)-(k-b)*(comb(j,2)-comb(b,2))+C(1,L)-j-(n-2)-2*strong for b in range(1,j))
    return max(terms)
@cache
def whittle(B,t):
    base=oldlittle(B,t)
    if t!=2 or B.K!=8:return base
    return min(base,absolute(B)+(B.N-2))
stitch.little=whittle
acacia.little=whittle
