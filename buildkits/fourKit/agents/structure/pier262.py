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
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'pier262.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libpier262.so'))
    def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,P,P)(get('pier262'))
@lru_cache(3000)
def bars(n,L,k,A,T,Q,r,s,modes,Ep):
    values=(n,L,k,A,T,Q,len(modes),*modes,Ep,r,s)
    output=(I*(5*(1+A*T)))()
    assert run((I*len(values))(*values),output)==0
    return output
def profile(n,L,k,A,T,Q,r,s,modes,z,e):
    H=e-Q*(r+s)+r*s;Ep=H+(-H)%4
    vals=bars(n,L,k,A,T,Q,r,s,modes,Ep)
    return tuple(vals[i*(A*T+1)+max(0,A*T-z-e)]for i in range(5))
