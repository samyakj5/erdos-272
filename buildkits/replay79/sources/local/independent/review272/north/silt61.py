"""Use the location of c in the forced regular grid."""
from nearest61 import *
import nearest61, port80
from array import array
from math import gcd
import ctypes, sys
@lru_cache(11000)
def candidates(n,L,j,d,m,K):
    seq=[]
    for low,rem,items in flank.pre(n,L,j,d,m):
        I=array('i',items)
        for i in range(0,len(I),5):
            v=I[i+3]//d
            if d==6 and gcd(d,v)==1:continue
            I[i]=max(0,I[i]-flank.fee(n,d,v)-K+4)
        seq.append((low,rem,I))
    return seq
@lru_cache(300000)
def intervals(n,o,z,L,j,d,m,K):
    out=[]
    for low,rem,I in candidates(n,L,j,d,m,K):
        if 'speed70'in sys.modules:
            import speed70
            value=speed70.stairs(n,o,z,len(I)//5,rem,ctypes.cast(I.buffer_info()[0],speed70.IP))
        elif '--boost' in sys.argv:
            value=flank.kernel(n,o,z,len(I)//5,rem,I.buffer_info()[0])
        else:value=flank.reference(n,o,z,I,rem)
        assert value>=0
        if '--audit'in sys.argv:assert value==flank.reference(n,o,z,I,rem)
        out.append((low,value))
    return tuple(out)
@lru_cache(300000)
def hitcost(n,k,h,L,d,o,z,R,D,j,t,inside):
    F=rates(n,L,t)
    cap=visible(n,o,z,d*D+1-o,R,n-d*D-R)
    if inside:
        # c is first. Other hit classes avoid c, hence their rows have size at
        # least h and the avoiding k-row has at most k−1 available partners.
        H=rates(n,h,t)
        root=min(F[h],F[h-1]+cap)
        # The only central partner might be c itself, already removed from
        # the partner list. Never assume a central partner in the tail.
        tail=sum(H[k-1]-(k-1)*i for i in range(1,j))
        return root+tail
    return sum(min(F[k]-k*i,F[k-1]-(k-1)*i+cap)for i in range(j))
@lru_cache(500000)
def step(n,k,h,L,d,o,z,R,low,allow):
    g=1+(n-1)//d
    best=flank.ar.erosion(g,L,k+1)
    for j,v in enumerate(low,1):
        e=flank.ar.erosion(g,L,j)
        if e>=best:break
        if e+v>=best:continue
        if d>9:best=e+v;continue
        for K in (L,h):
            # If c is not common, all regular lengths < h must span at
            # least j+1 grid terms including c, if any are present.
            lower=v
            if K==L:
                missing=sum(max(0,min(i-j+1,g+1-i))-max(0,min(i-j,g+1-i))
                            for i in range(L,min(h,g+1)))
                lower=max(lower,missing)
            if lower+e>=best:continue
            lo=lower;hi=min(best-e,125)
            while lo<hi:
                m=(lo+hi)//2
                possible=False
                for D,U in intervals(n,o,z,L,j,d,m,K):
                    if all(U+hitcost(n,k,h,L,d,o,z,R,D,j,t,K==h)>a for t,a in enumerate(allow,1)):
                        possible=True;break
                if possible:hi=m
                else:lo=m+1
            best=min(best,e+lo)
    return best

def grid(B,G,L,allow):
    n=B.N;k=B.K;h=B.H
    assert L==k<h<=10 and B.branch==1
    X=Geometry(B,G)
    R=max(0,min(X.A,X.T)-X.mid)
    lo,_=flank.base(n,k,h,L,tuple(allow))
    return [0,0]+[step(n,k,h,L,d,G.hi,G.hz,R,lo,tuple(allow)) for d in range(2,(n-1)//(L-1)+1)]
def tighten(B,G,X,s,p,C,W,Z,L,credit,old,held,goal,away,rw,dbg=False):
    import aligned80 as parity80
    n=B.N;k=B.K;h=B.H
    A=max(0,((n+1)**2-G.D)//4)
    R,O,b=port80.pool2(n,k,h,L,2,G.hi,G.hz,s,port80.plans(B)[p][0],0,X.A,X.T)
    if h>k:
        O1,_,U,_=away
        R1,_,b1=port80.pool2(n,k,h,L,1,G.hi,G.hz,s,port80.plans(B)[p][0],0,X.A,X.T)
    charge=held
    nearcap=INF
    if finalprice(n,G,L,h,credit,R,O,W,charge)<=goal:return goal
    for _ in range(12):
        # Under failure the step-two loss is at most f.
        f=old-goal-1-sum(charge)+charge[2]
        assert f>=charge[2]>=0
        def price(T,H,hmin):
            return parity80.chargegrid(n,T-1,H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,L,f,False,hmin,tuple(max(0,old-goal-1-sum(charge))+g for g in charge))
        check=old,sum(charge),W,Z
        W=min(W,price(L,h,0))
        Z=min(Z,W)
        if h>k:Z=min(Z,price(L,k,h))
        old=min(old,(R+O+Z-max(0,b-C))//2)
        if B.branch==2 and B.pair:
            r,a,bE=port80.pool2(n,k,h,k,2,G.hi,G.hz,s,port80.plans(B)[0][0],rebate(n,k),X.A,X.T)
            old=min(old,(r+a+Z-max(0,bE-C))//2)
        if h>k:
            near=price(h,h,0)
            if n==61 and k==6 and h in (7,8) and B.branch==1:
                import scalar61
                near=min(near,scalar61.scalar(h,old-goal-1,charge))
            nearcap=min(nearcap,near)
            U=min(U,(O+near)//2)
            old=min(old,(R+rw)//2+U,R1+U,(2*R1+O+near-max(0,min(b1,b)-C))//2)
        if dbg:print('parity',p,f,W,Z,old,sum(charge),W,Z,goal)
        if old-sum(charge)<=goal:return goal
        target=goal+credit+sum(charge)
        add=grid(B,G,L,[target,2*target-W+1])
        charge=[max(a,b)for a,b in zip(add,charge)]
        if old-sum(charge)<=goal or finalprice(n,G,L,h,credit,R,O,W,charge)<=goal:return goal
        if check==(old,sum(charge),W,Z):break
    if h>k:
        return port80.joint(B,G,X,p,old,Z,charge,goal,away,rw,dbg,nearcap)
    return old-sum(charge)
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    orig=port80.grid;orig_t=port80.tighten
    try:
        port80.grid=grid;port80.tighten=tighten
        return nearest61.gates(B,G,limit,level,refined,dbg,early)
    finally:
        port80.grid=orig;port80.tighten=orig_t

