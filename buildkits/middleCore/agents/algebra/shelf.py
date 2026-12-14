"""At most one heavily used step among repeated six-term progressions."""
from driftwood import *
from bare import degrees
@cache
def represent(n,h,M):
    if h==7:return extra(n,h,M)
    marks=[degrees(n,6,min(x,n-1-x)) for x in range(n)]
    roots=max(degrees(n,6,x,2)for x in range((n+1)//2))
    p=sorted(marks,reverse=True)
    total=sum(p[:h])+min(M,h)-1
    for m in range(h+1,M+1):
        via=(n-6-m)//5
        total=max(total,sum(p[:h-1])+min(p[h-1],via)+m-1)
    return min(roots+total,extra(n,h,M))
@cache
def special(n):
    return tuple(d for d in range(2,n)if (n+d-1)//d in (6,11,12))
def limited(B,G,X,M):
    n=B.N;h=B.H
    A=max(0,nr.S.m(n)-G.D//4+3)
    def bound(d0):
        def slot(n,a,t,o,z,e,d,L,W,w):
            c=tidal.shared(n,a,t,o,z,e,d,L,W,w)
            if L!=6:return c
            b=(n+d-1)//d
            restricted=d0!=d
            if b==6:
                if restricted:return min(c,2 if h>7 else 8)
                return min(c,M+1 if h>7 else max(18,M+6))
            if b in (11,12) and W==(2*L-6)*d+2:
                m=(1 if h>7 else 7)if restricted else M
                return min(c,m+2+(3 if d%2==0 else 0))
            return c
        crochet.single=slot
        return bramble.orig_grid.__wrapped__(n,6,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,0,INF)
    tok=bramble._current.set(X.mid)
    before=crochet.single
    try:return max((bound(d)for d in special(n)),default=INF)
    finally:crochet.single=before;bramble._current.reset(tok)
@cache
def virtual(n,h):
    r=7-int(h>7)
    rates=trellis.direct(n,2,7,10)
    C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    fees=[]
    for j in range(1,5):
        a=6-j
        fees.append(C(h)+(j-1)*C(r)-r*comb(j,2)+a*C(a)-a*a*(a+2*j-1)//2+2*(C(1)-6))
    return max(fees)
def giant_clip(B,G,goal,level=2,limit=8,dbg=False):
    previous=second_clip(B,G,goal,level,limit,dbg)
    if previous<=goal or B.K!=7 or B.branch!=1:return previous
    n=B.N;h=B.H
    X=Geometry(B,G,level)
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    U=X.near(1)
    def ok(c,g,u):
        val=(c-rho+u)//2-g
        held=0
        for _ in range(7):
            if val-held<=goal:return True
            need=goal+g+held+1
            x=sum(pinecone.stepcosts(B,G,7,[need-1,2*need-u-1]))
            if x<=held:break
            held=x
        if dbg:print('giant',c,g,u,val-goal,held,val-held-goal)
        return val-held<=goal
    base,*other=sharpened(B)
    if any(not ok(c,g,U)for c,g in other):return previous
    g=base[1]
    partial=expanded(n,7,h,2) if h==7 else meeting(n,7,h,2)
    A=max(0,nr.S.m(n)-G.D//4+3)
    U8=nr.inward(n,7,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T)
    count=base_count(n,h)
    def small(M):
        cheap=min(U,reduced(B,G,X,M))
        if ok(virtual(n,h),g,U):cheap=min(cheap,limited(B,G,X,M))
        d=represent(n,h,M)
        if dbg:print('clipping',M,U,cheap,U8,count,d)
        return ok(min(partial,base[0]),g,cheap) and ok(base[0],g,min(cheap,U8+d))
    for M in range(7,n-6):
        if M+1>n-6:break
        if ok(missing(B,G,X,M,rho),g,U):
            if small(M):return goal
            break
    return previous
stitch.price=giant_clip
