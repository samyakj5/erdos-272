from bud2 import *
from garland2 import *
from sep80 import single
@lru_cache(50000)
def chargegrid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg=False):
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
        x,y=middle(M,M,L,d,b,o,z,A,W,W2,s,e1,e2,False,side)
        if b<2*L-1:y=min(y,3 if d%2==0 else 0)
        u,t=sides(M,d,L,o,z,left,right)
        cap[d,1]=min(u,x);cap[d,2]=min(t,y)
        cap[d,1]=min(cap[d,1],single(M,left,right,o,z,e,d,L,W,w))
        if cap[d,2]:cap[d,2]=min(cap[d,2],single(M,left,right,o,z,e,d,L,W2,w))
        if side>=3*d and o<(L-3)*d+1 and side*(L-3)*d>z+e:
            cap[d,2]=min(cap[d,2],o)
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
        fees+=full
        others=cap[d,2]
        if clear and a==2:
            count=1+(o+2*d-2)//d
            interior=max(0,min(s,r,t)-(M-w))
            others=min(others,count+interior)
        if a==2 and d>=2 and side>mid+d and (W-o)*(side-mid)>z and (W2-o)*(side-mid-d)>z:
            others=min(others,1+(r+2*d-2)//d)
        cut[d,2]=max(0,min(full-hub,cap[d,2]-others))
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
    start=fees+sum(cap.values())-sum(cut.values())
    return revised(start,cap,cut,given,E,M,L,dbg)
def entrance(M,L,H,A,o,z,e,w,mid,left,right,dbg=False):
    return chargegrid(M,L,H,A,o,z,e,w,mid,left,right,0,INF,dbg)
def install():
    mg.midgrid=chargegrid
    nr.inward=entrance
def undo():
    mg.midgrid=midgrid
    nr.inward=inward

install()
