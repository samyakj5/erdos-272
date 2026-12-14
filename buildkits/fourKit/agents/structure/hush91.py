"""Optional compiled implementation of the layer and downset recurrences."""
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
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'hush91.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libhush91.so'))
    def get(f):return (f,lib)
I=ct.c_int
scratch=(I*(2*37*1300))()
layer=ct.CFUNCTYPE(I,*([I]*9+[P]))(get('hush91'))
ext=ct.CFUNCTYPE(I,*([I]*7+[P]))(get('endpoint83'))
@lru_cache(20000)
def allowance(A,T,H,Q,D,o,r,s,low):
    assert o>=0 and 0<=low<10**6
    ans=layer(A,T,H,Q,D,o,r,s,low,scratch)
    assert ans>=0
    if '--audit84' in sys.argv:
        import hush91ref
        assert ans==hush91ref.allowance(A,T,H,Q,D,o,r,s,low)
    return ans
@lru_cache(6000)
def endpoint(A,T,o,H,b,D,ask,dbg=False):
    if H>b*b:return False
    assert -10**8<ask<10**8
    ans=ext(A,T,o,H,b,D,ask,scratch)
    assert ans>=0
    if '--audit84' in sys.argv:
        import extend74
        assert bool(ans)==extend74.endpoint(A,T,o,H,b,D,ask,dbg)
    return bool(ans)

if __name__=='__main__':
    from random import Random
    sys.path.insert(0,str(here))
    assert '--audit84' in sys.argv
    rng=Random(12232)
    for _ in range(350):
        A=rng.randint(8,30);T=rng.randint(8,30)
        Q=rng.randint(3,min(A,T))
        r=rng.randint(0,min(4,Q-2));s=rng.randint(0,min(4,Q-2))
        H=rng.randint(1,(Q-r-1)*(Q-s-1))
        D=rng.randint(0,145)
        allowance(A,T,H,Q,D,rng.randint(0,7),r,s,rng.randint(0,22))
    for _ in range(80):
        A=rng.randint(5,19);T=rng.randint(5,19)
        Q=rng.randint(2,min(A,T));b=Q-1
        H=rng.randint(1,b*b)
        D=rng.randint(0,75);o=rng.randint(1,4)
        endpoint(A,T,o,H,b,D,(H*D)//b+H*o-rng.randint(0,12))
    print('agreed: 350 layer and 80 endpoint tests')
