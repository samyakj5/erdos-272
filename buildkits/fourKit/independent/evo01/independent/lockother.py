"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
if sys.platform=='darwin':
    lib=ct.CDLL(os.environ.get('LLVM_DYLIB','/opt/homebrew/opt/llvm/lib/libLLVM.dylib'))
    arch='AArch64' if platform.machine() in ('arm64','aarch64') else 'X86'
    for part in ['TargetInfo','Target','TargetMC','AsmPrinter','AsmParser']:
        getattr(lib,'LLVMInitialize'+arch+part)()
    lib.LLVMLinkInMCJIT()
    buf=P();mod=P();err=ct.c_char_p();engine=P()
    ref=ct.byref
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'lockother.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'liblockother.so'))
    def get(f):return (f,lib)
I=ct.c_int

from functools import cache
from keystone import tax
tally=ct.CFUNCTYPE(I,*([I]*9+[P,P]))(get('tally'))
@cache
def init(n):
 return (I*(n*n))(*(tax(n,x,y) if x!=y else 0 for x in range(n) for y in range(n)))
@lru_cache(150000)
def direct(n,p,L,R,z,e,h,b,bonus):
 out=(I*7)()
 v=tally(n,p,L,R,z,e,h,b,bonus,init(n),out)
 assert v>=0
 return v,tuple(out)
def quick(n,o,a,z,e,h,b,bonus,goal=10**7,verbose=False):
 if a<=0:return 10**7
 v=0
 for left in range(o+1):
    p=left+a-1;right=left+n-o-1
    q,d=direct(n,p,left,right,z,e,h,b,bonus)
    if verbose:print('part',n,left,p,right,z,e,h,b,bonus,q,d)
    v=max(v,q)
    if v>goal:return v
 return v
if __name__=='__main__':
 import time
 for args in [(58,1,29,102,117,5,1,60),(58,0,22,232,49,5,2,60),(52,0,24,157,66,5,1,54),(48,4,21,55,72,5,1,50),(36,4,15,35,48,5,1,38),(30,4,12,28,29,5,1,32)]:
    t=time.monotonic();quick(*args,verbose=True);print('elapsed',time.monotonic()-t)


