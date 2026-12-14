"""Use actual reserve alternatives in the direct measured-member grid descent."""
from tidal import *
@cache
def sharpened(B):
    n=B.N;k=B.K;h=B.H;L=k
    assert k==7 and B.branch==1
    rates=trellis.direct(n,2,L,10)
    C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    r=k-int(h>k)
    d=max(0,gain(B)-shortreserve(n,k))
    def pair(j,u,v):
        a=u-j;b=v-j
        return C(h)+(j-1)*C(r)-r*comb(j,2)+min(a*C(b)-b*a*(a+2*j-1)//2,b*C(a)-a*b*(b+2*j-1)//2)
    G=gain(B);d1=max(d,shortgain(B))
    j=k-2
    partial=max(C(h)+(b-1)*C(r)-r*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))+C(1)-j
                for b in range(1,j))
    # Pair of short members through both distinguished positions.
    no=max(pair(i,k,k)for i in range(2,k-1))
    one=max(pair(i,k-1,k)for i in range(1,k-1))
    few=max(pair(i,k-1,k-1)for i in range(2,k-1))
    small=min(max(pair(i,k-2,k)for i in range(1,k-2)),max(pair(i,k-2,k-1)for i in range(2,k-1)))
    dense=max(partial,max(pair(i,k-1,k-1)for i in range(2,k-2)))
    return ((no,G),(one,G-1),(few,G-k),(small,d),(dense,d1))
def subtract(B,G,goal,level=2,dbg=False):
    if B.branch!=1 or B.K!=7:return clip(B,G,goal,level,dbg)
    X=Geometry(B,G,level)
    U=X.near(1);rho=lantern.bounty(X)
    if rho>0:rho+=3
    for cap,g in sorted(sharpened(B),key=lambda x:x[0]-2*x[1],reverse=True):
        val=(cap-rho+U)//2-g
        held=0
        for _ in range(7):
            if val-held<=goal:break
            need=goal+g+held+1
            x=sum(pinecone.stepcosts(B,G,7,[need-1,2*need-U-1]))
            if x<=held:break
            held=x
        if dbg:print('swell',B.N,cap,g,val-goal,held,val-held-goal)
        if val-held>goal:return min(val-held,clip(B,G,goal,level,dbg))
    return goal
pinecone.clipscore=subtract
