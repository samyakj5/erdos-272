from shoal import *
import bramble,tidal,estuary
@cache
def giant(n,h):
    rates=trellis.direct(n,2,7,10)
    C=lambda q:q*(n-2)-comb(q,2)+rates[q]
    r=7-int(h>7)
    return max(C(h)+(j-1)*C(r)-r*comb(j,2)+(6-j)*C(7-j)-(7-j)*(15-comb(j,2))
                for j in range(1,6)),C(1)-6
def missing(B,G,X,M,rho):
    n=B.N;h=B.H
    d,paid=giant(n,h)
    a,b=sorted((X.A,X.T));q=X.mid;z=G.hz;o=G.hi
    ext=core_ext(n,2,M+1,6)
    cost=min(paid,ext)-rho
    if M+1<=2*q+1:
        fee=closepair(n,a,b,q,z,o,M+1)
        cost=max(cost,min(paid-rho,fee,ext))
    return d+cost+rho
def reduced(B,G,X,M,dbg=False):
    n=B.N;h=B.H
    def slot(n,a,t,o,z,e,d,L,W,w):
        c=tidal.shared(n,a,t,o,z,e,d,L,W,w)
        b=(n+d-1)//d
        if L==6 and b==6:
            c=min(c,M+1 if h>7 else max(18,M+6))
        return c
    A=max(0,nr.S.m(n)-G.D//4+3)
    tok=bramble._current.set(X.mid)
    before=crochet.single
    crochet.single=slot
    try:return bramble.orig_grid.__wrapped__(n,6,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,0,INF,dbg)
    finally:crochet.single=before;bramble._current.reset(tok)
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
        d=43+n-2 if h==7 else min(count,h*((n-2)//5)+M-1)
        if dbg:print('clipping',M,U,cheap,U8,count,d)
        return ok(min(partial,base[0]),g,cheap) and ok(base[0],g,min(cheap,U8+d))
    for M in [7,10,12,15,18,21,24,28,32,40,50,60]:
        if M+1>n-6:break
        if ok(missing(B,G,X,M,rho),g,U):
            if small(M):return goal
            break
    return previous
stitch.price=giant_clip
