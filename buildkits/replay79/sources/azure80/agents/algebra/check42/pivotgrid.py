"""Grid loss refinement. All regular hulls and the ordinary intervals contain p."""
from window80 import *
import port80
from array import array

@lru_cache(16000)
def near_candidates(n,L,j,d,m,depth):
    seq=[]
    for low,rem,items in candidates(n,L,j,d,m):
        I=array('i',items)
        H=n+1-(j-1)*d
        for i in range(0,len(I),5):
            dy=(H+1-I[i+2])//2
            # I[i+3]=d*(x+y+j-1).  Kernel subtracts o from I[i+1].
            I[i+1]=max(I[i+1],depth+dy-I[i+3])
        seq.append((low,rem,I))
    return seq

@lru_cache(200000)
def near_intervals(n,o,z,L,j,d,m,s):
    out=[]
    for low,rem,I in near_candidates(n,L,j,d,m,s+o):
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

@lru_cache(100000)
def near_hit(n,k,h,L,d,o,z,R,D,j,t,s):
    F=rates(n,L,t)
    full=F[h]+(j-1)*F[k]-k*comb(j,2)
    depth=max(d*D+1-o,s-(j-1)*d)
    cap=visible(n,o,z,depth,R,min(n+1-depth-R,n-d*D-R))
    return full-max(0,F[h]-F[h-1]-cap)-sum(max(0,F[k]-F[k-1]-i-cap)for i in range(1,j))

@lru_cache(200000)
def near_step(n,k,h,L,d,o,z,R,low,allow,s):
    g=1+(n-1)//d
    best=flank.ar.erosion(g,L,k+1)
    for j,v in enumerate(low,1):
        e=flank.ar.erosion(g,L,j)
        if e>=best:break
        if e+v>=best:continue
        if d>9:best=e+v;continue
        lo=v;hi=min(best-e,125)
        while lo<hi:
            m=(lo+hi)//2
            possible=False
            for D,U in near_intervals(n,o,z,L,j,d,m,s):
                if all(U+near_hit(n,k,h,L,d,o,z,R,D,j,t,s)>a for t,a in enumerate(allow,1)):
                    possible=True;break
            if possible:hi=m
            else:lo=m+1
        best=min(best,e+lo)
    return best

def grid(B,G,L,allow):
    n=B.N;k=B.K;h=B.H
    X=Geometry(B,G)
    s=min(X.A,X.T)
    R=max(0,s-X.mid)
    lo,_=flank.base(n,k,h,L,tuple(allow))
    return [0,0]+[near_step(n,k,h,L,d,G.hi,G.hz,R,lo,tuple(allow),s) for d in range(2,(n-1)//(L-1)+1)]
