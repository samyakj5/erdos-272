"""Conditional one-label price when many step-two regulars are present."""
from narrowed import *

@cache
def side_data(n,L,m):
    g=(n+1)//2
    count=(g+1)**2//4-comb(L,2)-m
    if count<=(L-1)*(g+2-L):return 0,g
    s=(g+2-isqrt(4*m+(g+1)%2))//2
    j=1
    while j<g and ar.erosion(g,L,j+1)<=m:j+=1
    return s,j

@cache
def side_active(n,L,m,W):
    s,j=side_data(n,L,m)
    for t in range(min(W,s-1),isqrt(m),-1):
        q=m//t+1
        if q<=s-L+1 and q+t<=s:
            return 2*t-ceilroot(4*(t*t-m))
    return (n+1)//2

@cache
def projected(n,L,m,h,d,r):
    # Regular threshold L, cap m, original minimum core length h, original step d, slot r.
    g=(n+1)//2
    s,j=side_data(n,L,m)
    if s==0:return g,0,0
    if d%2==0:
        a=d//2
        W=min((h-3)*a+1,max((h-4)*a+2,n//2+1-(h-1)*a))
        if r==2:W=(2*h-6)*a+2
        return side_active(n,L,m,W),j,0
    a=d
    b=h//2
    if b<3:return g,0,0
    ok=s>=a and (s-1)*(s-a+1)>m+(comb(L,2)if a<L-1 else 0)
    if ok:
        W=min((b-2)*a+1,max((b-3)*a+2,n//2+1-(b-1)*a))
        if r==2:W=(2*b-4)*a+2
    else:
        W=min((b-3)*a+1,max((b-4)*a+2,n//2+1-(b-1)*a))
        if r==2:W=(2*b-5)*a+2
    return side_active(n,L,m,W),0,S.bnd(n,2*d)
def half(U):return (U+2)//2

@lru_cache(90000)
def midgrid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg=False):
    side=min(left,right)
    E={};cap={};sep={};proj={}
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
        old=cap[d,1],cap[d,2]
        for h in (1,2):
            U=E[d,h]
            projected_cap,inter,align=projected(M,charge,m,L,d,h)
            if align:align=min(align,(U+4*d-2)//(2*d))
            proj[d,h]=projected_cap,inter,align
            cap[d,h]=min(cap[d,h],half(U)+projected_cap+inter+align)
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
        if dbg:print(d,old,'parity',cap[d,1],cap[d,2],'fee',bfee,'proj',proj[d,1],proj[d,2])
    given=[]
    for a,b,c in edges(M,L):
        U=max(E[a],E[b])
        ua,ia,aa=proj[a]
        ub,ib,ab=proj[b]
        joint=half(U)+max(ua,ub)+max(ia,ib)+aa+ab
        val=cap[a]+cap[b]-min(sep[b[0]],U,joint)-c
        if val>0:given.append((val,a,b))
    total=fees+sum(cap.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total
def midnear(X,s,charge,m,dbg=False):
    q=inner_near(X,s)
    B=X.B;G=X.G
    if s!=1 or B.N!=B.M or B.lower()<7 or not X.level:return q
    A=max(0,S.m(B.N)-G.D//4+3)
    h=B.V if hasattr(B,'V') else B.M
    return min(q,midgrid(B.N,B.lower()-1,h,A,G.hi,G.hz,G.he,B.M-G.lo,X.mid,X.A,X.T,charge,m,dbg))

import reservoir as rs
def contingent(B,G,goal,lo,hi,level=2,limit=8,dbg=False):
    k=B.K;charge=k+1
    assert B.N==B.M and 120<=B.N<=240 and k>=7 and not B.through
    def project(B,G,L,allow):
        vals=stepcosts(B,G,L,allow)
        if L<=charge:vals[2]=max(vals[2],lo)
        return vals
    def payment(B,L,allow):return sum(project(B,G,L,allow))
    restore=Geometry.near
    Geometry.near=(inner_near if hi==INF else lambda X,s:midnear(X,s,charge,hi))
    try:
        rs.stepcosts=project
        value=rs.reduced(B,G,goal,level,limit,dbg)
        if value[0]>goal:
            ar.gridloss=payment
            value=min(value,lensgrid.powerful(B,G,goal,level,limit,dbg))
    finally:
        rs.stepcosts=stepcosts
        ar.gridloss=cv.gridloss
        Geometry.near=restore
    if dbg:print('contingent',lo,hi,value[0]-goal)
    return value

def guarded(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=flow(B,G,limit,level,refined,dbg,early)
    if not level or B.K<7:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    if old[0]<=goal:return old
    if G.hi==G.lo and G.la==G.ha and G.hi<B.N and (B.N-G.hi+1-G.la)%2:
        return goal,0,'par'
    n=B.N
    point=(3*n+2)//5
    hi=contingent(B,G,goal,point+1,INF,level,limit,dbg)
    span=n//8
    if hi[0]>goal:
        hi2=contingent(B,G,goal,point+span+1,INF,level,limit,dbg)
        if hi2[0]>goal:return old
        hi=contingent(B,G,goal,point+1,point+span,level,limit,dbg)
        if hi[0]>goal:return old
    lo=contingent(B,G,goal,0,point,level,limit,dbg)
    if lo[0]>goal:
        lo1=contingent(B,G,goal,point-span+1,point,level,limit,dbg)
        if lo1[0]>goal:return old
        lo=contingent(B,G,goal,0,point-span,level,limit,dbg)
    return min(old,(max(goal,hi[0],lo[0]),point,'mask'))
verifier.estimate=guarded
if __name__=='__main__':
    if march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()]):raise SystemExit(2)
