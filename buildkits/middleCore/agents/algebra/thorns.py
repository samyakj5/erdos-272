"""One-label slots with multiplicity and common-interval restrictions."""
import maskgrid as mg, narrowed as nr
from maskgrid import *

@cache
def core_width(s,e,n):
    if 4*e>=3*s*s:return n
    return 1+2*s-ceilroot(4*(s*s-e))

def no_exterior(s,e,width):
    a=min(s,width)
    return 4*e<4*s*a-a*a

def fee2(n,d,L,H,j,v,a,C,s,o,z,e,mid,b):
    # Separate the terms paid in every case from those using the repeated-label slot.
    if C and no_exterior(s,e,(L-1)*d) and z+e<s*(2*L-3)*d:
        m=(2+(o-2)//d)//(L-1)
        C=min(C,max(m-2,0)*((b+d-1)//d))
    clear=s>=3*d and o<(L-3)*d+1
    if clear and no_exterior(s,e,(L-3)*d) and z+e<s*(2*L-5)*d:
        v=min(v,2);j=min(j,2);C=0
    if d==1:
        if no_exterior(s,e,L-1) and o<3*(L-1):
            cmax=max(0,1+(1+(z+e)//s)//(L-1)-2) if s else C
            C=min(C,2*cmax)
        return C,C,False
    hub=C+max(0,v-a)
    few=2*a+max(0,v-a)
    leaves=min(H,d-1)
    many=min(v+(leaves-1)*j,2*H) if leaves>=2 else 0
    full=max(hub+max(few,many),3*v)
    return full,hub,clear and b+d<=s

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
    total=fees+sum(cap.values())-sum(cut.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total

def entrance(M,L,H,A,o,z,e,w,mid,left,right,dbg=False):
    return chargegrid(M,L,H,A,o,z,e,w,mid,left,right,0,INF,dbg)
def install():
    mg.midgrid=chargegrid
    nr.inward=entrance
def undo():
    mg.midgrid=midgrid
    nr.inward=inward
if __name__=='__main__':
    import spectrum
    install()
    if march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()]):raise SystemExit(2)
