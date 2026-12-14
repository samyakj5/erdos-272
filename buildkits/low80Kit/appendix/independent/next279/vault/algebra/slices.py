"""Broken pairs in the ordinary union and weighted interval bills."""
from narrow import *
import plus
from functools import lru_cache

@lru_cache(70)
def holefees(M,u):
    V=[]
    for g in range(1,M):
        J=0
        for grp,bd,sz in plus.ideal_groups(g):
            a=u*bd-sz
            for h,p in grp:
                r=min(2*u,(M-1-g)//(g//h))
                a+=p*r-rebate(h,u,r)
            J=max(a,J)
        V.extend([J+len(div[g])]*(M-g))
    return [0]+list(accumulate(sorted(V,reverse=True)))

def total_anchors(B,G,t):
    M=B.M;k=B.K;L=B.lower()
    o=G.hi;z=G.hz;D=(M-G.lo-1+G.ha)//2
    D=max(1,isqrt(z)+1,D)
    S2=D*z+z*z//D
    cut=max(0,(M-1)//(L-1-t)-1)
    small=max(1,B.N-o-cut-D)
    corner=min(z,(z//small)**2)*cut
    if z>comb(M,2):return z*star(M,t,1)
    fee=holefees(M,t)[z]
    return min(z*star(M,t,1),S2+z*(o-2)+fee+corner)

def slices(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if level==0 or B.K<6:return narrow(B,G,limit,level,refined,dbg,early)
    early=early if early is not None else -10**8
    M=B.M;k=B.K;L=B.lower()
    X=Geometry(B,G,2)
    old=(10**12,0,'skip')
    if L in QNEW and k>=11:
        q=price_new(B,G,L,X.near(1),B.branch==2)
        if q<G.D:old=((q+B.budget4())//4+1,0,'rate')
        if old[0]<=early:return old
    old=min(old,clusters(B,G,limit,level,refined,dbg,early))
    if old[0]<=early:return old
    Y=Geometry(replace(B,branch=2),G,2)
    rep=multi(X) if B.branch==1 and k>=7 else 0
    heavy=light=old
    U=U2=V=V2=wp=sp=0
    for t in range(1,(L-2)//3+2):
        if t>1:
            j=X.near(t-1);U+=j;U2+=(2*t-1)*j
            if B.branch==1 and k>=7:
                y=Y.near(t-1)
                z=min(j,y+rep+min(chosen_singles(M,k,t-1),triple_packing(M,k,t,0)))
                wp+=z;sp+=(2*t-1)*z
                V+=y;V2+=(2*t-1)*y
                s=min(wp,V+(t-1)*rep+triple_packing(M,k,t,1))
                r=min(sp,V2+(t*t-1)*rep+triple_packing(M,k,t,2))
        else:s=r=0
        a=L-1-t
        if a<t:continue
        if B.branch==2 or k<7:s=U;r=U2
        v=G.hi
        tx=v*star(M,t,k)+(star(M,t,B.V)-star(M,t,k) if v else 0)
        edges=total_anchors(B,G,t)
        box=tx+edges//a
        heavy=min(heavy,((box+U2)//(t*t),t,'break'))
        light=min(light,((box+r)//(t*t),t,'breaklight'))
        if max(heavy,light)[0]<=early:return max(heavy,light)
        if k>=7:
            edge=edges*a//(L-2)
            cost,base=exactcost(B,t,v)
            got=(cost+a*U+U2+tx+edge)//((L-1)*t)
            low=(base+a*s+r+tx+edge)//((L-1)*t)
            heavy=min(heavy,(got,t,'tie'))
            light=min(light,(low,t,'tielight'))
            if dbg:print(t,box,cost,base,U,U2,s,r,tx,edge,heavy,light)
        if max(heavy,light)[0]<=early:return max(heavy,light)
    return max(heavy,light)
verifier.estimate=slices
if __name__=='__main__':
    trial(*[int(x) for x in sys.argv[1:] if x.isdigit()])
