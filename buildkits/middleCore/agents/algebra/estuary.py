"""Price one-label members of size at least eight separately from all size seven."""
from ripple import *
@cache
def base_count(n,h):
    if h==7:return 43+n-2
    return ranked_hit(n,7,h,1,1)
def second_clip(B,G,goal,level=2,limit=8,dbg=False):
    previous=reset(B,G,goal,level,limit,dbg)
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
        if dbg:print('estuary',c,g,u,val-goal,held,val-held-goal)
        return val-held<=goal
    base,*other=sharpened(B)
    if any(not ok(c,g,U)for c,g in other):return previous
    g=base[1]
    partial=expanded(n,7,h,2) if h==7 else meeting(n,7,h,2)
    if not ok(min(partial,base[0]),g,U):return previous
    A=max(0,nr.S.m(n)-G.D//4+3)
    U8=nr.inward(n,7,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T)
    count=base_count(n,h)
    if dbg:print('estuary slots',U,U8,count)
    if ok(base[0],g,min(U,U8+count)):return goal
    return previous
stitch.price=second_clip
