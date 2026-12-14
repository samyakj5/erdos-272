"""Optional integer accelerators, automatic random regressions when run directly."""
from sweep import *
from field import field,Slender,survey
import ctypes,sys,functools,economy,private,sharp
from pathlib import Path
I=ctypes.c_int
IP=ctypes.POINTER(I)
def bind(name,n,param=True):
    call=ctypes.CFUNCTYPE(I,*([I]*n+([IP] if param else [])))
    if sys.platform=='darwin':
        v=lib.LLVMGetFunctionAddress(ee,name.encode())
        if not v: raise RuntimeError(name)
        return call(v)
    return call((name,lib))
if sys.platform=='darwin':
    from accel_sharp import lib,P,ref
    fp=bytes(Path(__file__).with_suffix('.bc'))
    buf=P();mod=P();err=ctypes.c_char_p();ee=P()
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(fp,ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('Bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(ee),mod,3,ref(err)):raise RuntimeError(err.value)
else:lib=ctypes.CDLL(str(Path(__file__).parent/'libreactor.so'))
cSeated=bind('seats',13)
cVert=bind('vertices',4)
cGrid=bind('pergrid',15)
cNear=bind('nearsum',15,False)
@cache
def edgelist(M,L):
    v=[]
    for (d,i),(e,j),p in economy.edges(M,L):v.extend([2*d+i-1,2*e+j-1,p])
    assert len(v)<16000*3 and all(0<=n<10**7 for n in v)
    return len(v)//3,(I*len(v))(*v)
@lru_cache(60000)
def seats(M,N,L,H,A,o,z,w,mid,side,hmin=0,k=0):
    return cSeated(M,N,L,H,A,o,z,w,min(mid,100000000),side,hmin,k,*edgelist(M,L))
@lru_cache(128)
def rows(M,L,t):
    v=[0]*M
    for g in range(1,M):v.extend(private.price_row(M,L,t,g)+[0]*(M-g))
    assert len(v)==M*M and all(0<=n<1024 for n in v)
    return (I*len(v))(*v)
@lru_cache(80000)
def verts(M,L,t,D,z,w):
    if w<=2 or z<=0 or D<=0:return 0
    return cVert(M,D,z,w,rows(M,L,t))
def parms(X,s):
    B=X.B;G=X.G
    assert 1<=s<=5 and B.lower()>=3*s+2 and 150<=B.N<=B.M<=300
    return (B.N,B.M,B.lower(),s,G.D,X.A,X.T,min(X.mid,100000000),G.hi,G.hz,G.he,X.level,G.lo,G.la,G.ha)
def pergrid(X,s):
    v=(I*130)()
    n=cGrid(*parms(X,s),v)
    return v[:n+1]
def near(X,s):
    if not s:return 0
    B=X.B;G=X.G
    v=near_min(*parms(X,s))
    if s!=1 or not X.level:return v
    H=B.V if isinstance(B,Joint) or B.through else B.M
    A=max(0,S.m(B.N)-G.D//4+3)
    return min(v,seats(B.M,B.N,B.lower()-1,H,A,G.hi,G.hz,B.M-G.lo,X.mid,min(X.A,X.T)))
near_min=lru_cache(140000)(cNear)
oldseats=economy.seat_slots
oldverts=private.shape_cost
def install():
    S.eligible=lru_cache(290000)(S.eligible)
    economy.seat_slots=seats;private.shape_cost=verts
    Geometry.near=near
def regress(n=5000):
    from random import Random
    rng=Random(972810)
    it=0
    for i in range(n):
        m=rng.choice((150,152,160,170,181,201,218,240,257,268,282,299))
        n0=max(150,m-rng.randint(0,10))
        k=rng.randint(5,16)
        h=rng.randint(k,18)
        s=rng.randint(1,(k-2)//3)
        B=Joint(n0,m,k,k,h,h,False,rng.randrange(1,3))
        D=rng.randint(0,(m+1)**2)
        g=Geo(D)
        for _ in range(rng.randint(0,33)):
            g=g.tighten(n0,m)
            if g is None:break
            z=verifier.split_box(g,n0,m,0)
            if not z:break
            g=rng.choice(z)
        if g is None:continue
        G=g.tighten(n0,m)
        if G is None:continue
        X=Geometry(B,G,rng.randrange(3))
        L=B.lower();A=max(0,S.m(B.N)-G.D//4+3)
        p=(m,n0,L-1,h,A,G.hi,G.hz,m-G.lo,X.mid,min(X.A,X.T),h if i%2 else 0,k if i%2 else 0)
        a=seats(*p);b=oldseats(*p)
        assert a==b,('Seats',a,b,p)
        t=rng.randint(2,min(4,L-2))
        w=rng.randint(max(1,n0-G.hi),m-G.lo) if m>G.lo else 0
        p=(m,L,t,max(1,(w-1+G.ha)//2),min(2000,G.hz),w)
        a=verts(*p);b=oldverts(*p)
        assert a==b,('Verts',a,b,p)
        u=pergrid(X,s)
        if i%4==0:
            z=[0]+[sharp.more(X,s,d) for d in range(1,len(u))]
            assert u==z,('Grid',parms(X,s),u,z)
        assert sum(u)==near_min(*parms(X,s))
        it+=1
    print('Agreement',it,'nonempty boxes of',n)
if __name__=='__main__':regress(*[int(x)for x in sys.argv if x.isdigit()])
