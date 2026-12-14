"""Requires k=h=4 and global hull pivot. Second result includes excess over n−1 short reserve."""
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
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'wing305.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libwing305.so'))
    def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,*(I,)*8,P)(get('wing305'))
def trial(n,A,T,z,e,l,wanted,mode=0,dbg=False):
    assert __debug__ and 22<=n<=58 and 1<=A<=T and 0<=l<=n+1-A-T and 0<=z<=(A-1)*(T-1) and e>=0 and 0<=wanted<=z+e and 0<=mode<=2
    d=(I*16)()
    ans=run(n,A,T,z,e,l,wanted,mode,d)
    if dbg:print('trial',n,A,T,z,e,l,wanted,mode,ans,*list(d))
    return ans
