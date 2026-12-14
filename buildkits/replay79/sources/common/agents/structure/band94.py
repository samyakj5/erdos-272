"""Geometry for a full board of size n. At most one ordinary arm term unless midpoint."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent.parent/'independent/next279/vault/algebra'))
from inside14 import *
from phaseband4 import reach

def nonmid(n,d,L,o,z,a,b):
    # a,b lower bounds on arm lengths, including the common pivot.
    # Test y in the arm a and number retained in its own arm at most one.
    # Return lower bound on the number of uncovered partners or n if impossible.
    if min(a,b)<1:return 0
    # Every interval on this arm sees y and P on this same arm,
    # so all P but at most one are in O or on the opposite arm.
    # If it crosses the whole arm from one exterior to the other,
    # the gap across a can be at most 2d.
    single=n-a>=(L-2)*d+1
    split=(o>0 and a<2*d and n-a>=(L-3)*d+2)
    if not (single or split):return n
    # If y has two visible terms in J_y, their pair is uncovered,
    # crossing p. Exclude that under the following conditions.
    clear=min(a,b)>=d and min((a-1)*(b-d+1),(b-1)*(a-d+1))>z
    if not clear:return 0
    if not split:return (L-2)*d+1
    return min((L-2)*d+1,max((L-3)*d+2,n+1-2*d))

def phase(n,L,d,o,z,left,right,w,root):
    a=nonmid(n,d,L,o,z,left,right)
    b=nonmid(n,d,L,o,z,right,left)
    m=0 if d%2 else (S.bnd(n,d)-1 if root else S.bnd(n,d//2)-2)
    q=min(a,b)
    u=active(q,o,z,n) if q<n else o
    if q>o:
        u=min(u,o+(z//(a-o) if a<n else 0)+(z//(b-o) if b<n else 0))
    first=m+u
    W2=(2*L-5)*d+2
    m2=(2 if root else 3) if d%2==0 else 0
    second=m2+active(W2,o,z,n)
    return first,second

@lru_cache(50000)
def chargegrid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg=False,hmin=0):
    side=min(left,right)
    common=core_width(side,e,M)
    E={};cap={};sep={};proj={};cut={}
    fees=0
    for d,v,j,a,W,W2 in slot_parameters(M,M,L):
        b=S.bnd(M,d)
        s=sep[d]=M-w+separator(w,A,d)
        q=E[d,1]=min(active(W,o,z,M),S.eligible(M,S.m(M)-A,W))
        e1=min(s,q)
        r=E[d,2]=min(active(W2,o,z,M),S.eligible(M,S.m(M)-A,W2))
        e2=min(s,r) if a==2 else 0
        x,y=middle(M,M,L,d,b,o,z,A,W,W2,s,e1,e2,b<hmin-1,side)
        if b<2*L-1:y=min(y,3 if d%2==0 else 0)
        u,t=sides(M,d,L,o,z,left,right)
        cap[d,1]=min(u,x,single(M,left,right,o,z,e,d,L,W,w))
        cap[d,2]=min(t,y,single(M,left,right,o,z,e,d,L,W2,w)) if y else 0
        first,second=phase(M,L,d,o,z,left,right,w,b<hmin-1)
        cap[d,1]=min(cap[d,1],first)
        cap[d,2]=min(cap[d,2],second)
        first,second=reach(M,L,d,left,right,z,e)
        cap[d,1]=min(cap[d,1],first)
        cap[d,2]=min(cap[d,2],second)
        if m<INF:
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
        full,hub,clear=fee2(M,d,L,H,j,v,a,C,side,o,z,e,mid,common)
        if b<hmin-1:full=hub=0;clear=False
        if not cap[d,2]:
            full=min(full,max(3,min(H,d-1)) if d>1 else 0)
            if not cap[d,1] or (o==0 and M-side<(L-2)*d+1 and b<=2*L-3):full=0
            hub=min(hub,full)
        fees+=full
        others=cap[d,2]
        if clear and a==2:
            count=1+(o+2*d-2)//d
            interior=max(0,min(s,r,t)-(M-w))
            others=min(others,count+interior)
        if a==2 and d>=2 and side>mid+d and (W-o)*(side-mid)>z and (W2-o)*(side-mid-d)>z:
            others=min(others,1+(r+2*d-2)//d)
        cut[d,2]=min(full-hub,cap[d,2]-others)
        cut[d,1]=0
        if dbg:print('spindle',d,'slots',cap[d,1],cap[d,2],'fee',full,hub,'cut',cut[d,2])
    given=[]
    for a,b,c in edges(M,L):
        U=max(E[a],E[b])
        joint=U
        if m<INF:
            ua,ia,aa=proj[a]
            ub,ib,ab=proj[b]
            joint=min(U,half(U)+max(ua,ub)+max(ia,ib)+aa+ab)
        val=cap[a]+cap[b]-min(sep[b[0]],joint)-c-cut[a]-cut[b]
        if val>0:given.append((val,a,b))
    total=fees+sum(cap.values())-sum(cut.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total

def entrance(M,L,H,A,o,z,e,w,mid,left,right,dbg=False):
    return chargegrid(M,L,H,A,o,z,e,w,mid,left,right,0,INF,dbg)
