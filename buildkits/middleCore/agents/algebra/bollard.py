"""All later anchors avoid the distinguished point. Count only one-label cores through it."""
from mooring import *
@cache
def slanted(B):
    n=B.N;h=B.H;k=7
    assert h>k
    local=towline.direct(n,2,min(h,9),10)
    assert all(b>=a-(min(h,9)-4) for a,b in zip(local,local[1:]))
    def C(r):return r*(n-2)-comb(r,2)+local[r]
    first=h*(n-2)-comb(h,2)+trellis.direct(n,2,k,10)[h]
    def pair(j,u,v):
        a=u-j;b=v-j
        return first+(j-1)*C(6)-6*comb(j,2)+min(a*C(b)-b*a*(a+2*j-1)//2,b*C(a)-a*b*(b+2*j-1)//2)
    j=5
    dense=max(first+(b-1)*C(6)-6*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))+C(1)-j for b in range(1,j))
    no=max(pair(i,k,k)for i in range(2,6))
    one=max(pair(i,6,k)for i in range(1,6))
    few=max(pair(i,6,6)for i in range(2,6))
    small=min(max(pair(i,5,7)for i in range(1,5)),max(pair(i,5,6) for i in range(2,6)))
    dense=max(dense,max(pair(i,6,6)for i in range(2,5)))
    return tuple(c+min(h,9)-7 for c in (no,one,few,small,dense))
def alternative(B,X):
    opts=choices(B,X)
    if B.H==7:return opts
    z=slanted(B)
    return tuple((min(c,z[min(i,4)]),g)for i,(c,g)in enumerate(opts))
@cache
def hasroot(n):
    return max(degrees(n,6,x,2)for x in range((n+1)//2))
def offroot(B,G,goal,level=2,limit=8,dbg=False):
    prev=projected(B,G,goal,level,limit,dbg)
    if prev<=goal or B.K!=7 or B.branch!=1:return prev
    n=B.N;h=B.H;X=Geometry(B,G,level)
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    U=X.near(1)
    raw=bay.rowprice(B,G,U,dbg)
    def ok(c,g,u,W=0):
        val=min(raw,(c-rho+u)//2)-g
        held=0
        for _ in range(7):
            if val-held<=goal:return True
            need=goal+g+held+1
            x=sum(pinecone.stepcosts(B,G,7,[need-1,2*need-max(u,W)-1]))
            if x<=held:break
            held=x
        return val-held<=goal
    base,*other=alternative(B,X)
    partial=expanded(n,7,h,2)if h==7 else meeting(n,7,h,2)
    A=max(0,nr.S.m(n)-G.D//4+3)
    U8=nr.inward(n,7,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T)
    for b,(c,g)in enumerate((base,*other)):
        if ok(c,g,U):continue
        low=7;high=min(n-6,geom6(B,X))
        while low<high:
            mid=(low+high)//2
            if ok(missing(B,G,X,mid,rho),g,U):high=mid
            else:low=mid+1
        M=high
        # Retain no restriction on repetitions if M=n-6.
        cheap=min(U,reduced(B,G,X,M))
        if ok(virtual(n,h),g,U):cheap=min(cheap,limited(B,G,X,M))
        if dbg:print('cove',c,g,M,U,cheap,U8,reduced_count(n,h,M))
        if ok(c,g,cheap):continue
        if not ok(partial,g,cheap):
            if dbg:print("witness",b,c,g,cheap,raw,goal)
            return prev
        if ok(c,g,min(cheap,U8+reduced_count(n,h,M))):continue
        if h==7 or not ok(c,g,min(cheap,U8+hasroot(n)+M-1),cheap):return prev
    return goal
stitch.price=offroot
