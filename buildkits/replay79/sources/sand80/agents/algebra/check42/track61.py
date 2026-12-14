"""Fixed integer pivot with one residue and all grid lengths coupled."""
from joint61 import *
from functools import cache
@cache
def pack(k,w):
    from itertools import combinations
    return max(len(s) for m in range(w+1) for s in combinations(range(w),m)
               if all(j-i in (1,k-2,k-1) for i,j in combinations(s,2)))
@cache
def large_grid(n,h,d,p):
    out=[0]*d
    for i in range(p+1):
        out[i%d]+=max(0,1+(n-1-i)//d-max(h-1,(p-i+d-1)//d))
    return tuple(out)
@cache
def capacity(n,L,d):
    g=1+(n-1)//d
    return sum(min(s,g+1-s)for s in range(L,g+1))
@lru_cache(220000)
def ratesat(n,h,L,p,c,restricted=False):
    assert 0<=c<=p<n
    ans=[0,0]
    for d in range(2,(n-1)//(L-1)+1):
        x=c//d
        y=(n-1-c)//d
        r=(p-c+d-1)//d
        short=sum(max(0,min(x,s-1-r)-max(0,s-1-y)+1)for s in range(L,h))
        if restricted:
            width=max(0,min(x,L-1-r)-max(0,L-1-y)+1)
            short-=width-pack(L,width)
        v=large_grid(n,h,d,p)
        mx=max(max(v),short+v[c%d])
        assert mx<=capacity(n,L,d)
        ans.append(capacity(n,L,d)-mx)
    return tuple(ans)
@lru_cache(220000)
def orientation(n,h,L,a,b,r,held,restricted=False):
    if min(a,b)<=0:return sum(held)
    # Include both placements of the arms after reflecting to have c<=p.
    best=10**9
    for l,u in ((a,b),(b,a)):
        for p in range(max(l-1,r),n-u+1):
            rate=ratesat(n,h,L,p,p-r,restricted)
            assert len(rate)==len(held)
            best=min(best,sum(map(max,held,rate)))
    return best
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
            for r2 in range(r,n):
                vr,wr,lr=depth(r2)
                if val<=goal+lr:return goal
                if check(r2,vr,wr,lr):continue
                exact=orientation(n,h,L,a,b,r2,tuple(held),p==2 and B.branch==1)
                if not check(r2,vr,wr,exact):
                    if dbg:print('track miss',r2,vr,wr,exact,val,Z)
                    return val-sum(held)
            return goal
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
