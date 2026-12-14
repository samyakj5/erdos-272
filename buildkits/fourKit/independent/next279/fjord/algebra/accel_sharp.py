import ctypes
from pathlib import Path
from sharp import *
import os, platform
P=ctypes.c_void_p
lib=ctypes.CDLL(os.environ.get('LLVM_DYLIB','/opt/homebrew/opt/llvm/lib/libLLVM.dylib'))
arch='AArch64' if platform.machine() in ('arm64','aarch64') else 'X86'
for part in ['TargetInfo','Target','TargetMC','AsmPrinter','AsmParser']:
    getattr(lib,'LLVMInitialize'+arch+part)()
lib.LLVMLinkInMCJIT()
bc_path=bytes(Path(__file__).parent/'sharp.bc')
buf=P();mod=P();err=ctypes.c_char_p();engine=P()
ref=ctypes.byref
if lib.LLVMCreateMemoryBufferWithContentsOfFile(bc_path,ref(buf),ref(err)):raise RuntimeError(err.value)
if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('Bitcode')
if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError(err.value)
lib.LLVMGetFunctionAddress.restype=ctypes.c_uint64
ptr=lib.LLVMGetFunctionAddress(engine,b'nearsum')
if not ptr:raise RuntimeError('Symbol')
near_call=ctypes.CFUNCTYPE(ctypes.c_int,*([ctypes.c_int]*15))(ptr)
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
    n=R0.randint(80,119)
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
