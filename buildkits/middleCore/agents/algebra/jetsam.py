"""Counts for all repeated cores under a cap on their size."""
from shoal7 import *
import shoal7
@cache
def extra(n,h,M):
    if h==7:return 43+min(n-2,max(36,2*M+4))
    per=(n-2)//5
    overall=min(h*per,h*(n-1-h)//5+1,h*(n-1-h+per)//6)
    cost=overall+min(M,h)-1
    for m in range(h+1,M+1):
        via=1+(n-6-m)//5
        cost=max(cost,min(overall,(h-1)*per+via)+m-1)
    return cost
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
        d=extra(n,h,M)
        if dbg:print('clipping',M,U,cheap,U8,count,d)
        return ok(min(partial,base[0]),g,cheap) and ok(base[0],g,min(cheap,U8+d))
    for M in range(7,n-6):
        if M+1>n-6:break
        if ok(missing(B,G,X,M,rho),g,U):
            if small(M):return goal
            break
    return previous
stitch.price=giant_clip
