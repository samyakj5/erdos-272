"""Split the shortest six-member branch by its least pairwise overlap."""
from canal import *
def five_labels(B,X):
    n=B.N;o=X.G.hi;z=X.G.hz;q=X.mid;a,t=sorted((X.A,X.T))
    # One-label extensions of a fixed five-term progression, regular allowed.
    u=min(neighbor(n,o,z,q,a,5),adjacent(n,o,z,q,a,t,5))-6
    if n-o>=3*((n-1)//4)and a>2*((o-1)//2)and a>q+2*((o-1)//3):
        u=min(u,n-a+3)
    return min(n-5,max(2*q+1,u))
def choices(B,X):
    prev=sharpened(B)
    n=B.N;h=B.H;k=7
    C=lambda q:q*(n-2)-comb(q,2)+trellis.direct(n,2,7,10)[q]
    r=k-int(h>k)
    def hit(j):
        return C(h)+(j-1)*C(r)-r*comb(j,2)
    def pair(j):
        return hit(j)+(6-j)*C(6-j)-(6-j)**2*(6+j-1)//2
    def partial(b):
        return hit(b)+(4-b)*C(6-b)-(6-b)*(6-comb(b,2))+2*C(2)-18
    g=prev[-1][1]
    easy=max(pair(2),pair(3),partial(2),partial(3))
    D=five_labels(B,X)
    u=min(n-5,(n-6+2*D)//2)
    return (*prev[:-1],(easy,g),(prev[-1][0],max(g,gain(B)-u)))
def higher(B,G,goal,level=2,limit=8,dbg=False):
    prev=projected(B,G,goal,level,limit,dbg)
    if prev<=goal or B.K!=7 or B.branch!=1:return prev
    n=B.N;h=B.H;X=Geometry(B,G,level)
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    U=X.near(1)
    raw=bay.rowprice(B,G,U,dbg)
    def ok(c,g,u):
        val=min(raw,(c-rho+u)//2)-g
        held=0
        for _ in range(7):
            if val-held<=goal:return True
            need=goal+g+held+1
            x=sum(pinecone.stepcosts(B,G,7,[need-1,2*need-u-1]))
            if x<=held:break
            held=x
        return val-held<=goal
    base,*other=choices(B,X)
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
        if b or not ok(partial,g,cheap):
            if dbg:print("witness",b,c,g,cheap,raw,goal)
            return prev
        if not ok(c,g,min(cheap,U8+reduced_count(n,h,M))):return prev
    return goal
stitch.price=higher
