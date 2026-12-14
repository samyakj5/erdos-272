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
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'span264.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libspan264.so'))
    def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,*(I,)*9)(get('span264'))
@lru_cache(180000)
def price(n,A,T,z,e,h=4,k=None,through=False):
    assert __debug__ and A>0 and T>0 and 0<=n+1-A-T and z>=0 and e>=0
    vals=[run(n,A,T,z,e,h,h if k is None else k,x,int(through))for x in range(n+2-A-T)]
    assert min(vals)>=0
    return max(vals)
def apply(B,G,goal,bonus=0):
    assert __debug__
    n=B.N
    if n!=B.M or not 8<=n<=69 or B.through or B.lower()<4 or G.lo!=G.hi:return False
    if not 3<=B.V<=10:return False
    o=G.lo
    for a in range(G.la,G.ha+1):
        if (n+1-o-a)%2:continue
        A=(n+1-o-a)//2;T=A+a
        if A<=0:return False
        holes=(G.D-a*a-o*(2*n+2-o))//4
        z=min(G.hz,holes-G.le)
        e=min(G.he,holes-G.lz)
        if z<G.lz or e<G.le:continue
        if price(n,A,T,z,e,B.V)>goal+bonus:return False
    return True


def direct(n,A,T,z,e,h=4):
    """For second and largest avoiding sizes exactly four."""
    assert h==4
    root=price(n,A,T,z,e,4,4,True)
    full=price(n,A,T,z,e,4)
    return max(full+1,min(full,root)+n-1)
