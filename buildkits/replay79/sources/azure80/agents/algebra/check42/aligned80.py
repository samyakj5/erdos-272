"""If every admissible label misses one regular of a given step,
the core residues are fixed modulo the gcd with that step."""
from math import gcd
from functools import lru_cache
from band102 import *
from projection80 import projected
@lru_cache(25000)
def costs(g,L):
    return tuple(sum(min(i,g-i+1)-max(0,min(i-j,g-i+1))
                 for i in range(L,g+1))for j in range(g+1))
@lru_cache(60000)
def fixed(n,B,m):
    from bisect import bisect_right
    out=[]
    for r in range(2,len(m)):
        g=1+(n-1)//r
        t=costs(g,B)
        if m[r]>=t[-1]:continue
        x=(bisect_right(t,m[r])-1)*r
        out.append((r,x))
    return tuple(out)
def reduce_d(n,d,W,o,z,s,L,m):
    g=1
    for r,h in fixed(n,L,m):
        if s>h and (W-o)*(s-h)>z:
            g=gcd(d,g*r//gcd(g,r))
    return d//g
@lru_cache(50000)
def chargegrid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg=False,hmin=0,caps=()):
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
        if caps:
            d0=reduce_d(M,d,W,o,z,side,charge,caps)
            if d0==1:
                full=hub
            elif singleSlot:
                full=min(full,max(3,d0-1)if d0>=3 else 2)
                hub=min(hub,full)
        fees+=full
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
            joint=min(U,half(U)+ua+ub+max(ia,ib)+aa+ab)
        val=cap[a]+cap[b]-min(sep[b[0]],joint)-c-cut[a]-cut[b]
        if val>0:given.append((val,a,b))
    total=fees+sum(cap.values())-sum(cut.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total

