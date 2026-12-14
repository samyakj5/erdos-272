"""Use the location of c in the forced regular grid."""
from track61 import *
import track61, port80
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
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    orig=port80.grid
    try:
        port80.grid=grid
        return track61.gates(B,G,limit,level,refined,dbg,early)
    finally:
        port80.grid=orig
