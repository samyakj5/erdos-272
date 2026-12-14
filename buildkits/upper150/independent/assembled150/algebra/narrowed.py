"""Narrow the two one-label slots using the sides of the ordinary interval union."""
from reservoir import *
from economy import slot_parameters, separator, middle, edges

def sides(n,d,L,o,z,A,T,dbg=False):
    s=min(A,T)
    if s<d:return n,n
    covered=(s-1)*(s-d+1)>z
    # A witness label in J has at most one visible core term per core except
    # possibly for a bracketing pair. In the latter case one uses both sides of the label.
    def mask(w):
        if w<=o:return n
        # Both exterior tails remain possible unless one has insufficient space
        # and the visible segment is too large to be crossed.
        if n-s<w:return o
        return active(w,o,z,n)
    if s<2*d or o>=(L-2)*d+1:return n,n
    e1=mask((L-2)*d+1)
    e2=mask((2*L-3)*d+1)
    if not covered or d%2==0:
        if s<3*d or o>=(L-3)*d+1:return n,n
        w=(L-3)*d+1
        w2=(2*L-5)*d+1
        def bracket(w):
            if w>n-s:return 0
            b=s-2*d+2
            if w>o and z<b*(w-o):return 0
            return (6 if covered else n)
        e1=min(mask(w),e1+bracket(w))
        e2=min(mask(w2),e2+bracket(w2))
    return e1,e2

def occupancy(n,d,L,o,z,e,A,T,j,v):
    # If a label outside J has ≥3 occurrences, every ordinary interval contains the
    # middle part of an intervening core, since it meets the first and the last.
    s=min(A,T)
    if s<=0 or o>=(L-3)*d+1 or s<3*d:return j,v
    a=(L-3)*d
    if min(a,s)*s*3<=4*e:return j,v
    # A label in J requires all its cores to have a tail on the same side.
    # Their starts on that grid are at least L-2 apart, at most one spacing is L-2.
    b=1+(n-s-1)//d
    return min(j,max(2,1+(b-(L-2))//(L-1))),min(v,max(2,1+(b-(L-3))//(L-1)))

@lru_cache(60000)
def inward(M,L,H,A,o,z,e,w,mid,left,right,dbg=False):
    side=min(left,right)
    E={};cap={};sep={}
    fees=0
    for d,v,j,a,W,W2 in slot_parameters(M,M,L):
        b=S.bnd(M,d)
        s=sep[d]=M-w+separator(w,A,d)
        q=E[d,1]=min(active(W,o,z,M),S.eligible(M,S.m(M)-A,W))
        e1=min(s,q)
        r=E[d,2]=min(active(W2,o,z,M),S.eligible(M,S.m(M)-A,W2))
        e2=min(s,r) if a==2 else 0
        x,y=middle(M,M,L,d,b,o,z,A,W,W2,s,e1,e2,False,side)
        if b<2*L-1:y=min(y,3 if d%2==0 else 0)
        u,t=sides(M,d,L,o,z,left,right)
        cap[d,1]=min(u,x);cap[d,2]=min(t,y)
        if mid<side:
            hidden=(o+z//(side-mid)-2)//d
            j=min(j,max(2+(2*mid//d)//(L-1),(hidden+2)//(L-2)))
            v=min(v,max(2+(2*mid//d+1)//(L-2),(hidden+2)//(L-2)))
        j,v=occupancy(M,d,L,o,z,e,left,right,j,v)
        C=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
        hub=C+max(0,v-a)
        few=2*a+max(0,v-a)
        leaves=min(H,d-1)
        many=min(v+(leaves-1)*j,2*H) if leaves>=2 else 0
        bfee=C if d==1 else max(hub+max(few,many),3*v)
        fees+=bfee
        if dbg:print(d,x,y,'narrow',cap[d,1],cap[d,2],'fee',bfee)
    given=[]
    for a,b,c in edges(M,L):
        val=cap[a]+cap[b]-min(sep[b[0]],max(E[a],E[b]))-c
        if val>0:given.append((val,a,b))
    total=fees+sum(cap.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total

previous_near=Geometry.near
def inner_near(X,s):
    r=previous_near(X,s)
    B=X.B;G=X.G
    if s!=1 or B.N!=B.M or B.lower()<7 or not X.level:return r
    A=max(0,S.m(B.N)-G.D//4+3)
    h=B.V if hasattr(B,'V') else B.M
    return min(r,inward(B.N,B.lower()-1,h,A,G.hi,G.hz,G.he,B.M-G.lo,X.mid,X.A,X.T))
def narrow(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=flow(B,G,limit,level,refined,dbg,early)
    if not level or B.K<7:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    if old[0]<=goal:return old
    Geometry.near=inner_near
    try:
        v=min(old,reduced(B,G,goal,level,limit,dbg))
        if v[0]<=goal:return v
        return min(v,depthprice(B,G,goal,level,limit,dbg))
    finally:Geometry.near=previous_near
verifier.estimate=narrow
