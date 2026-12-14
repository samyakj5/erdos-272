"""Geometry for a full board of size n. At most one ordinary arm term unless midpoint."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent.parent/'independent/next279/vault/algebra'))
from inside14 import *
import rootmasks,twofilters
import phaseband5, repeat79, paircuts
from phaseband4 import reach,candidate,limits,grid
@lru_cache(50000)
def rootphase(n,L,d,A,B,z,e):
    w=A+B-1
    o=n-w
    if o<0:return n
    E=limits(A,B,z,e);G=limits(B,A,z,e)
    span=(L-1)*d
    sets=[0]*d
    for x in range(-o,n-span):
        sets[x%d]|=candidate(A,B,z,E,G,x,d,L)
    best=0
    top=(1<<w)-1
    base=grid(w,d)
    for r,m in enumerate(sets):
        common=(base<<r)&top
        ext=max(0,o-max(0,L-common.bit_count())) if m>>w else 0
        best=max(best,ext+(m&top&~common).bit_count())
    return best

def impossible_run(s,z,e,w):
    # w consecutive missing end columns before a later column in J
    if z*w+e*(w+1)<s*w*(w+1) or z+e<s*w+2*s-w-2:return True
    if s<=w+1:return False
    return ((w+1)*e<(s-1)*(s*(w+1)-z) and (s-1)*e<(w+1)*(s*(s-1)-z))

def fee2(n,d,L,H,j,v,a,C,s,o,z,e,mid,b):
    # Separate the terms paid in every case from those using the repeated-label slot.
    if C and no_exterior(s,e,(L-1)*d) and impossible_run(s,z,e,(2*L-3)*d):
        m=(2+(o-2)//d)//(L-1)
        C=min(C,max(m-2,0)*((b+d-1)//d))
    clear=s>=3*d and o<(L-3)*d+1
    clear=clear or (s>=3*d and b+2*d<=s and o<(L-2)*d+1)
    strong=clear or (s>=3*d and (s>2*d+mid or s>=2*d+b) and o<(3*(L-2)-2)*d+2)
    if strong and no_exterior(s,e,(L-2)*d) and impossible_run(s,z,e,(2*L-5)*d):
        v=min(v,2);j=min(j,2);C=0
    if d==1:return C,C,False,j,v
    hub=C+max(0,v-a)
    few=2*a+max(0,v-a)
    leaves=min(H,d-1)
    many=min(v+(leaves-1)*j,2*H) if leaves>=2 else 0
    full=max(hub+max(few,many),3*v if d>=3 else 0)
    return full,hub,clear and b+d<=s,j,v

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
    fullstep={}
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
        if d==1 and M-left-right+1>4 and M-left-right+1<=14 and side>=14:
            first,second=phaseband5.reach(M,L,d,left,right,z,e)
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
        full,hub,clear,j,v=fee2(M,d,L,H,j,v,a,C,side,o,z,e,mid,common)
        extraInterior=M
        exact=left>=1 and right>=1 and left+right==M+1-o==w+1
        if exact and d==1 and full and a==2:
            if o<3*(L-2) and no_exterior(side,e,L-1):
                if not repeat79.interior(left,right,o,z,e,2*L-3,L-1):
                    full=hub=0
        if exact:cap[d,1]=min(cap[d,1],paircuts.single(M,left,right,z,e,d,L))
        if exact and a==2 and d==1 and o<(2*L-4)*d+2:
            extraInterior=repeat79.interior(left,right,o,z,e,(L-2)*d,(L-1)*d)
        if exact and a==2 and d>=2 and (clear or (side>=3*d and common+2*d<=side and o<(2*L-6)*d+2)):
            extraInterior=repeat79.interior(left,right,o,z,e,(L-3)*d,(L-1)*d)
        cap[d,2]=min(cap[d,2],o+extraInterior)
        if b<hmin-1:full=hub=0;clear=False
        if not cap[d,2]:
            full=min(full,max(3 if d>=3 else 2,min(H,d-1)) if d>1 else 0)
            if not cap[d,1] or (o==0 and M-side<(L-2)*d+1 and b<=2*L-3):full=0
            hub=min(hub,full)
        # All core residues except possibly c's use longer cores.
        smallmask=hmin>L+1 and b>=hmin-1 and d>=3
        if smallmask:
            def leaves91(m):
                j2=min(j,(b-1)//(hmin-2))
                v2=min(v,b//(hmin-2))
                return min(2*H,max(v+(m-1)*j2,j+v2+(m-2)*j2))
            many=leaves91(min(H,d-1))
            full=min(full,max(3*v,hub+max(2*a+max(0,v-a),many)))
        if hmin and b<hmin-1 and b<=L+1 and min(left,right)>0:
            # All cores lie on c's residue. No label can lie there.
            inner=left+right-1
            outer=M-inner
            required=max(0,L-(inner+d-1)//d)
            first,second=phase(M,L,d,o,z,left,right,w,True)
            if required>0:
                # Use direct root-specific phase masks where needed.
                cap[d,1]=min(cap[d,1],rootphase(M,L,d,left,right,z,e))
        # If two leaf residues occur they use one label. With no second
        # slot, at most H−1 duplicate copies are needed on short grids.
        singleSlot=not cap[d,2]
        tight=singleSlot and b<=2*L-2
        if tight:
            full=min(full,max(3,H-1))
            hub=min(hub,full)
        if singleSlot:
            residues=min(d,M-(L-1)*d)
            if hmin>L+1:residues=min(residues,1+max(0,M-(hmin-2)*d))
            full=min(full,max(3,residues-1) if residues>=3 else (2 if residues==2 else 0))
            hub=min(hub,full)
        fees+=full
        fullstep[d]=full
        others=cap[d,2]
        if clear and a==2:
            count=1+(o+2*d-2)//d
            interior=max(0,min(s,r,t)-(M-w))
            if impossible_run(side,z,e,(L-3)*d):interior=0
            interior=min(interior,extraInterior)
            others=min(others,count+interior)
        if a==2 and d>=2 and side>mid+d and (W-o)*(side-mid)>z and (W2-o)*(side-mid-d)>z:
            others=min(others,1+(r+2*d-2)//d)
        cut[d,2]=min(full-hub,cap[d,2]-others)
        alternate=0
        if clear and a==2 and d>=2:
            # >=3 repeated exterior labels force all other cores onto one residue.
            few=hub+2*a+max(v-a,0)
            bound=max(2+interior, count+interior+few-a-full, count-1+interior+few-full)
            alternate=min(full-hub,cap[d,2]-bound)
        cut[d,1]=0
        if d>=H+1 and H>=4 and full>0:
            # H leaves already occupy every position of an avoider,
            # so at most H+1 different labels remain.
            if singleSlot:
                fewer=max(3,H-1-int(tight))
            else:
                many=leaves91(H-1) if smallmask else min(v+(H-2)*j,2*H)
                few=2*a+max(0,v-a)
                fewer=max(3*v,hub+max(few,many))
            cut[d,1]=max(0,min(full-fewer,full-hub-cut[d,2],cap[d,1]-H-1))
        # A triangle with all three labels duplicated has just three labels.
        if d>=3 and full>0:
            if singleSlot:
                less=max(2,min(H,d-1))
            else:
                many=leaves91(min(H,d-1)) if smallmask else min(v+(min(H,d-1)-1)*j,2*H)
                few=2*a+max(0,v-a)
                less=max(3*v-a,hub+max(few,many))
            saving=min(full-less,full-hub-cut[d,2],cap[d,1]-3)
            cut[d,1]=max(cut[d,1],saving)
        if alternate>cut[d,1]+cut[d,2]:
            cut[d,2]=alternate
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
    funded={}
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
            funded[a]=funded[b]=val
    if exact and hmin>=8 and o<=13 and L>=4:
        terms=tuple((d,cap[d,u]-funded.get((d,u),0))for d,u in cap if u==1 and S.bnd(M,d)<hmin-1)
        outer=[]
        for d in fullstep:
            b=S.bnd(M,d)
            if not (d>=2 and b<=2*L and hmin-1<=b<hmin+L-3):continue
            pot=fullstep[d]+sum(cap[d,u]-cut[d,u]-funded.get((d,u),0)for u in (1,2))
            outer.append((d,pot,cap[d,1],cap[d,2]))
        off=twofilters.combined(M,L,H,hmin,left,right,z,e,tuple(outer),terms)
        if dbg:print('mask improvement',terms,off)
        total-=off
    return total

def entrance(M,L,H,A,o,z,e,w,mid,left,right,dbg=False):
    return chargegrid(M,L,H,A,o,z,e,w,mid,left,right,0,INF,dbg)
