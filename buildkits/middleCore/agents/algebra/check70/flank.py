"""Depth bands and forced prefix payments on the two outer arms."""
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
        addr=lib.LLVMGetFunctionAddress(jit,b'staircharge')
        if not addr:raise RuntimeError('staircharge')
    else:
        so=ctypes.CDLL(str(Path(__file__).parent/'libflank.so'))
        addr=('staircharge',so)
    I=ctypes.c_int
    kernel=ctypes.CFUNCTYPE(I,*([I]*5+[ctypes.c_void_p]))(addr)

@cache
def fee(n,d,q):
    return max(cv.fixedfee(n,t,d,q)for t in range(1,5))

@lru_cache(9000)
def pre(n,L,j,d,m):
    g=1+(n-1)//d
    D=cv.depth(g,L,j,m)
    top=cv.depth(g,L,j,0)
    r=L-j
    H=n+1-(j-1)*d
    stride=(top-D+2)//2
    batches=[]
    for low in range(D,top+1,stride):
        rem=m-cv.centerloss(g,L,j,min(top,low+stride-1))
        if rem<0:continue
        high=min((n-1)//d-j+1,r+rem)
        items=array('i')
        for y in range(1,high+1):
            if cv.rectangle(y,y,r)>rem:break
            for x in range(y,high+1):
                u=cv.rectangle(x,y,r)
                q=x+y+j-1
                if u>rem or d*q>=n:break
                A=max(low,cv.depth(g,L,j,m-u))
                v=n-q-1+fee(n,d,q)-cv.absent(A,n//d,L,j,x,y,rem-u,q)
                a=vl.widthorder(d,q)*1000
                items.extend((max(0,v),d*(A-x)+1,H+1-2*d*y,d*q,a+(2*y if u else 0)))
                if x!=y:items.extend((max(0,v),d*(A-y)+1,H+1-2*d*x,d*q,a+(2*y+1 if u else 0)))
        # Group the two orientations into disjoint lists, ordered by the larger coordinate.
        assert items.itemsize==4
        order=sorted(range(0,len(items),5),key=lambda i:items[i+4]%1000)
        sorteditems=array('i')
        for i in order:sorteditems.extend(items[i:i+5])
        batches.append((low,rem,sorteditems))
    return batches

def envelope(ray):
    groups=[]
    for v in ray:
        l=1
        while groups and groups[-1][0]*l<v*groups[-1][1]:
            a,b=groups.pop();l+=b;v+=a
        groups.append((v,l))
    for v,l in groups:
        a,b=divmod(v,l)
        yield from [a+1]*b
        yield from [a]*(l-b)

def reference(n,o,z,items,m):
    rows={};base=0
    for r in range(0,len(items),5):
        w,a,b,q,group=items[r:r+5]
        a=min(a-o,(b-o)//2)
        t,tag=divmod(group,1000)
        b=max(a,n+1-o-q-a)
        if a>0 and a*b>z:
            u=z//a if z<=a*(b-a)else a+b-ceilroot(4*(a*b-z))
            w=min(w,(o+u)*t)
        if not tag:base+=w
        else:rows.setdefault(tag,[]).append(w)
    vals=[v for ray in rows.values()for v in envelope(ray)]
    return base+sum(sorted(vals,reverse=True)[:m])

@lru_cache(250000)
def fieldcap(n,o,z,L,j,d,m):
    vals=[]
    for D,rem,items in pre(n,L,j,d,m):
        if '--boost' in sys.argv:
            v=kernel(n,o,z,len(items)//5,rem,items.buffer_info()[0])
            if '--audit' in sys.argv:assert v==reference(n,o,z,items,rem)
        else:v=reference(n,o,z,items,rem)
        vals.append((D,v))
    return tuple(vals)

@lru_cache(150000)
def core(n,V,j,d,D,o,z,R):
    a=d*D+1-o
    if min(a,R)<=0 or a*R<=z:return 0
    x,y=sorted((a,R))
    t=z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z))
    cap=(o+t)*center.capray(n-d*D-R)
    return sum(max(0,n-1-V-i-cap) for i in range(j))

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
            fields=fieldcap(n,o,z,L,j,d,m)
            if all(cap<=t+core(n,V,j,d,D,o,z,R)for D,cap in fields):lo=m+1
            else:hi=m
        best=e+lo
    return best
def stepcosts(B,G,L,allow):
    n=B.N;k=B.K;V=B.V
    assert n==B.M and 70<=n<=240 and 1<=len(allow)<=4
    X=Geometry(B,G)
    R=max(0,min(X.A,X.T)-X.mid)
    lo,T=base(n,k,V,L,tuple(allow))
    o=G.hi;z=G.hz
    if '--round' in sys.argv:
        z=(z+31)//32*32
        R=R//5*5
    return [0,0]+[bound(n,k,V,L,d,o,z,R,lo,T) for d in range(2,(n-1)//(L-1)+1)]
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
        for i in range(1800):
            n=rng.randrange(70,80)
            L=rng.randrange(7,13);j=rng.randrange(1,L+1)
            d=rng.randrange(2,10);m=rng.randrange(125)
            fieldcap(n,rng.randrange(0,min(74,n+1)),rng.randrange(2300),L,j,d,m)
        print('1800 numerical checks passed')
    else:
        r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
        if r:sys.exit(2)
