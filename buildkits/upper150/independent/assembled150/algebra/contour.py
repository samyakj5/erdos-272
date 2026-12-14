"""A depth payment at each common grid root, with an optional integer accelerator."""
from lens import *
import arc as ar,cavity as cv,veil as vl
from math import gcd
from array import array
import ctypes,sys
from pathlib import Path
if '--boost' in sys.argv:
    if sys.platform=='darwin':
        from accel_sharp import lib,P,ref
        buf=P();module=P();err=ctypes.c_char_p();jit=P()
        if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(Path(__file__).with_suffix('.bc')),ref(buf),ref(err)):raise RuntimeError(err.value)
        if lib.LLVMParseBitcode2(buf,ref(module)):raise RuntimeError('bitcode')
        if lib.LLVMCreateJITCompilerForModule(ref(jit),module,3,ref(err)):raise RuntimeError(err.value)
        addr=lib.LLVMGetFunctionAddress(jit,b'outercost')
        if not addr:raise RuntimeError('outercost')
    else:
        so=ctypes.CDLL(str(Path(__file__).parent/'libcontour.so'))
        addr=('outercost',so)
    I=ctypes.c_int
    kernel=ctypes.CFUNCTYPE(I,*([I]*6+[ctypes.c_void_p]))(addr)

@cache
def fee(n,d,q):
    return max(cv.fixedfee(n,t,d,q)for t in range(1,5))
@lru_cache(18000)
def pre(n,L,j,d,m):
    D=cv.depth(1+(n-1)//d,L,j,m)
    r=max(0,L-j)
    items=array('i')
    for x in range(1,min((n-1)//d-j+1,r+m)+1):
        for y in range(1,x+1):
            a=cv.rectangle(x,y,r)
            q=x+y+j-1
            if a>m or d*q>=n:break
            # The forced missing rectangle also reduces the available depth deficit.
            D1=cv.depth(1+(n-1)//d,L,j,m-a)
            w=n-q-1+fee(n,d,q)-cv.absent(D1,n//d,L,j,x,y,m-a,q)
            b=d*(D1-x)
            items.extend((w,b+1,n-q*d-b,vl.widthorder(d,q),1+int(x!=y),int(not a)))
    assert items.itemsize==4
    return D,items
def reference(n,o,z,d,items,m):
    vals=[];base=0
    for r in range(0,len(items),6):
        w,a,b,ordr,mul,f=items[r:r+6]
        k=(a-1)//d
        q=(n-b-(a-1))//d
        v=min(w,vl.ordinary_fee(n,n,o,z,d,k,q))
        if f:base+=mul*v
        else:vals.extend([v]*mul)
    return base+sum(sorted(vals,reverse=True)[:m])

@lru_cache(450000)
def fieldcap(n,o,z,L,j,d,m):
    D,items=pre(n,L,j,d,m)
    if '--boost' in sys.argv:
        val=kernel(n,o,z,d,len(items)//6,m,items.buffer_info()[0])
        if '--audit' in sys.argv:assert val==reference(n,o,z,d,items,m)
    else:val=reference(n,o,z,d,items,m)
    return val,D

@lru_cache(220000)
def core(n,V,j,d,D,o,z,R):
    # Each common root has ordinary depth at least dD+1-o and an avoider with a central partner.
    b=d*D+1-o
    if b<=0 or R<=0 or b*R<=z:return 0
    g=n+1-o-b-R
    # The upper bound on o was subtracted in b. A radius-R-depth partner could lie on the other side.
    cap=(o+z//b+z//R)*center.capray(n-d*D-R)
    return j*max(0,n-V-j-cap)
@lru_cache(35000)
def base(n,k,V,L,allow):
    table=[ar.gaps(n,k,V,t,a)for t,a in enumerate(allow,1)]
    gaps=[max(0,max(v)-comb(max(0,L-j)+1,2))for j,v in enumerate(zip(*table),1)]
    threshold=[max(a-ar.common(n,k,V,t,j)for t,a in enumerate(allow,1))for j in range(1,k+1)]
    return tuple(gaps),tuple(threshold)
@lru_cache(250000)
def bound(n,k,V,L,d,o,z,R,low,threshold):
    g=1+(n-1)//d
    best=ar.erosion(g,L,k+1)
    for j,(v,t) in enumerate(zip(low,threshold),1):
        e=ar.erosion(g,L,j)
        if e>=best:break
        if e+v>=best:continue
        if d>9:
            best=e+v;continue
        hi=min(best-e,125)
        lo=v
        while lo<hi:
            m=(lo+hi)//2
            cap,D=fieldcap(n,o,z,L,j,d,m)
            if cap<=t+core(n,V,j,d,D,o,z,R):lo=m+1
            else:hi=m
        best=e+lo
    return best
def stepcosts(B,G,L,allow):
    n=B.N;k=B.K;V=B.V
    assert n==B.M and 120<=n<=240 and 1<=len(allow)<=4
    X=Geometry(B,G)
    R=max(0,min(X.A,X.T)-X.mid)
    lo,T=base(n,k,V,L,tuple(allow))
    o=G.hi;z=G.hz
    if '--round' in sys.argv:
        z=(z+31)//32*32
        R=R//5*5
    return [0,0]+[bound(n,k,V,L,d,o,z,R,lo[:k],T) for d in range(2,(n-1)//(L-1)+1)]
def depthprice(B,G,goal,level=2,limit=8,dbg=False):
    def project(B,L,allow):return sum(stepcosts(B,G,L,allow))
    ar.gridloss=project
    try:return lensgrid.powerful(B,G,goal,level,limit,dbg)
    finally:ar.gridloss=cv.gridloss
def best(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=finish(B,G,limit,level,refined,dbg,early)
    if not level:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    if old[0]<=goal:return old
    v=min(old,tariff.newer(B,G,goal,level,limit,dbg))
    if v[0]<=goal:return v
    return min(v,depthprice(B,G,goal,level,limit,dbg))
verifier.estimate=best
if __name__=='__main__':
    if '--audit' in sys.argv:
        import random
        rng=random.Random(576)
        for i in range(3500):
            n=rng.randrange(120,241)
            L=rng.randrange(7,13);j=rng.randrange(1,L+1)
            d=rng.randrange(2,10);m=rng.randrange(125)
            fieldcap(n,rng.randrange(0,74),rng.randrange(2300),L,j,d,m)
        print('3500 numerical checks passed')
    else:
        r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
        if r:sys.exit(2)
