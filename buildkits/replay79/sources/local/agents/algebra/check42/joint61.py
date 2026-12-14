"""Separately profile both depths in a same-row visibility comparison."""
from support61 import *
from port80 import interval
import support61 as previous
def joint(B,G,X,p,val,Z,held,goal,away,rw,dbg):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    assert h>k
    a,b=X.A,X.T
    r0=X.mid
    if min(a,b)<1:return val-sum(held)
    rows=port80.plans(B)[p][0]
    W=imports.Improved(n,n,k,k,h,h,True)
    near=one(Geometry(W,G,2),h,h)
    R,O,c=sharp(n,k,h,L,2,G.hi,G.hz,min(a,b),rows,0)
    Rt,Ot,ct=sharp(n,k,h,L,1,G.hi,G.hz,min(a,b),rows,0)
    s=min(a,b)
    vv=marginal(n,k,h,L,2,rows)
    st=marginal(n,k,h,L,1,rows)
    P=min(h,(n-1)//(k-1)) if B.branch==2 and not B.pair else 2
    def put(r,m):
        return max(interval(n,G.hi,G.hz,i,j,G.he,r,m)for i,j in ((a,b),(b,a)))
    def depth(r):
        x=put(r,2)
        v=min(away[1]-max(0,vv-x),max(O-max(0,vv-put(r,m))-2*(P-m)for m in range(2,P+1)))
        w=min(away[0]-max(0,st-x),max(Ot-max(0,st-put(r,m))-(P-m)for m in range(2,P+1)))
        # λ_b is bounded below separately by through-c location.
        loss=sum(map(max,room(n,h,L,r),held))
        return v,w,loss
    def check(r,v,w,loss):
        A1,A2=by_depth(n,h,L,G.hi,G.hz,s,r0,r)
        # R0, refined for two different arm lengths
        if r<s and r0<s:
            c0=visible(n,G.hi,G.hz,s-max(r,r0),max(a,b)-min(r,r0),r+r0)
            A1=min(A1,rates(n,L,1)[h-1]-(h-1)+c0)
            A2=min(A2,rates(n,L,2)[h-1]-(h-1)+c0)
        mark=marks(n,L,s-r,G.hi,G.hz)
        top=min(A1,mark,(A2+rw)//2)
        return min(val,A1+w,(A2+Z+v)//2,top+min(w,away[2],(v+near)//2))<=goal+loss
    r=0
    while r<n:
        v,w,loss=depth(r)
        if check(n-1,v,w,loss):return goal
        if not check(r,v,w,loss):
            if dbg:print('joint miss',r,v,w,loss,val,Z)
            return val-sum(held)
        start=r;end=n
        while start+1<end:
            mid=(start+end)//2
            if check(mid,v,w,loss):start=mid
            else:end=mid
        r=end
    return goal

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    orig=port80.joint
    try:
        port80.joint=joint
        return previous.gates(B,G,limit,level,refined,dbg,early)
    finally:
        port80.joint=orig
