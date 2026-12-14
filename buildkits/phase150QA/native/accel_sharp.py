import ctypes
from pathlib import Path
from sharp import *
lib = ctypes.CDLL(str(Path(__file__).resolve().parent / "libcheck_sharp.so"))
near_call = lib.nearsum
near_call.restype = ctypes.c_int
near_call.argtypes = [ctypes.c_int]*15
python_near=Geometry.near
def fast(self,s):
    if not s:return 0
    B=self.B;G=self.G
    return near_call(B.N,B.M,B.lower(),s,G.D,self.A,self.T,min(100000000,self.mid),
                       G.hi,G.hz,G.he,self.level,G.lo,G.la,G.ha)
Geometry.near=fast
if __name__=='__main__':
 from random import Random
 R0=Random(99234)
 for rep in range(1000):
    n=R0.randint(100,799)
    m=R0.randint(n,min(n+30,800))
    s=R0.randint(1,7)
    k=R0.randint(3*s+2,40)
    b=Improved(n,m,k,k,k,k)
    D=R0.randint(0,(m+1)**2)
    g=Geo(D)
    for i in range(R0.randint(0,12)):
        g=g.tighten(n,m)
        if g is None:break
        parts=verifier.split_box(g,n,m,0)
        if not parts:break
        g=R0.choice(parts)
    if g is None:continue
    g=g.tighten(n,m)
    if g is None:continue
    x=Geometry(b,g,R0.randint(0,2));z=python_near(x,s)
    assert fast(x,s)==z,(b,g,s,x.level,z,fast(x,s))
 print('Agreement')
