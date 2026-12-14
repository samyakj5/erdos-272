"""Use the nearest left and right pivot hits of a minimum c-avoider."""
from track61 import *
rescue=None
@lru_cache(110000)
def anchor(n,h,L,o,z,e,a,b,r,minimum):
    assert min(a,b)>0 and h>L
    # Every covered cell with i<r, i+j+1<h is missing. Also exclude
    # every ordinary cell under the unconditional minimum size.
    q=[max(0,b-z//(a-i)) for i in range(a)]
    f=[min(q[i],max(0,(h if i<r else minimum)-1-i))for i in range(a)]
    money=e-sum(f)
    if money<0:return -INF,-INF
    if r>=a:return INF,INF
    # The branch where the pivot p lies in the avoider. It is on the
    # same arm as c, and all intervals through c also contain p.
    P=INF if r==0 else mosaic.exact(o+z//(a-r),r)
    v1=rates(n,L,1);v2=rates(n,L,2)
    s1=v1[h-1]-(h-1);s2=v2[h-1]-(h-1)
    t1=v1[h-2]-2*(h-2);t2=v2[h-2]-2*(h-2)
    out1,out2=(min(v1[h],s1+P),min(v2[h],s2+P))if r else(-INF,-INF)
    # If p is absent, both nearest hits exist because the hull contains p.
    # Clip the distances at a,b. Additional distance outside J cannot help.
    residual=0
    rho=b
    for x in range(a):
        # Maintain the number of forced uncovered-by-avoider ordinary
        # cells not already included in the length exclusions.
        residual+=max(0,min(rho,q[x])-f[x])
        while residual>money and rho:
            residual-=sum(f[i]<rho<=q[i] for i in range(x+1))
            rho-=1
        if not rho:break
        ell=x+1
        if ell==r or 1<ell<r:continue # ell=1 bounds all such ell
        U=INF if ell==a else mosaic.exact(o+z//(a-max(r,ell)),abs(r-ell))
        V=visible(n,o,z,a-r,b-rho,r+rho)
        s=min(U,V)
        out1=max(out1,min(v1[h],s1+s,t1+U+V))
        out2=max(out2,min(v2[h],s2+s,t2+U+V))
    return out1,out2
@lru_cache(230000)
def fixed(n,h,L,p,c,restricted):
    if not restricted:return ratesat(n,h,L,p,c)
    assert L in (5,6) and h>L
    ans=[0,0]
    for d in range(2,(n-1)//(L-1)+1):
        x=c//d
        y=(n-1-c)//d
        r=(p-c+d-1)//d
        short=0
        for s in range(L,h):
            w=max(0,min(x,s-1-r)-max(0,s-1-y)+1)
            # In the no-short group there are only overlaps 1,2,k-1.
            if s==L:w=min(w,2+int(w==L))
            short+=w
        v=large_grid(n,h,d,p)
        mx=max(max(v),short+v[c%d])
        assert mx<=capacity(n,L,d)
        ans.append(capacity(n,L,d)-mx)
    return tuple(ans)
@lru_cache(150000)
def specific(n,h,L,a,b,r,held,restricted):
    stop=10**9
    for p in range(max(a-1,r),n-b+1):
        rate=fixed(n,h,L,p,p-r,restricted)
        assert len(held)==len(rate)
        stop=min(stop,sum(map(max,rate,held)))
    return stop
def joint(B,G,X,p,val,Z,held,goal,away,rw,dbg,nearcap=INF):
    n=B.N;k=B.K;h=B.H;L=B.lower()
    assert h>k
    a,b=X.A,X.T
    r0=X.mid
    if min(a,b)<1:return val-sum(held)
    rows=port80.plans(B)[p][0]
    W=imports.Improved(n,n,k,k,h,h,True)
    near=min(nearcap,one(Geometry(W,G,2),h,h))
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
                restricted=B.branch==1 and p==2
                assert B.branch==1 and L==k
                for x,y in ((a,b),(b,a)):
                    if n-y<r2:continue
                    A1,A2=anchor(n,h,L,G.hi,G.hz,G.he,x,y,r2,k if restricted else 3)
                    if min(A1,A2)<0:continue
                    h1,h2=by_depth(n,h,L,G.hi,G.hz,s,r0,r2)
                    A1=min(A1,h1)
                    A2=min(A2,h2)
                    top=min(A1,marks(n,L,x-r2,G.hi,G.hz),(A2+rw)//2)
                    cv=interval(n,G.hi,G.hz,x,y,G.he,r2,2)
                    ax=min(vr,away[1]-max(0,vv-cv))
                    ay=min(wr,away[0]-max(0,st-cv))
                    Z0=min(val,A1+ay,(A2+Z+ax)//2,top+min(ay,away[2],(ax+near)//2))
                    if Z0<=goal+lr:continue
                    exact=specific(n,h,L,x,y,r2,tuple(held),restricted)
                    if Z0>goal+exact:
                        if rescue is not None and rescue(n,h,L,x,y,r2,tuple(held),restricted,G.hi,G.hz,G.he,min(ay,away[2],(ax+near)//2),Z0,goal,exact,dbg,Z+ax,rw):continue
                        if dbg:print('nearest miss',p,r2,x,y,A1,A2,ax,ay,top,near,exact,val,Z,Z0,goal)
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
