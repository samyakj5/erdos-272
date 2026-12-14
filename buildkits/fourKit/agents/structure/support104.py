"""Optional compiled implementation of the short-support maximum."""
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
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'support104.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libsupport104.so'))
    def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,P,I)(get('supports104'))
@lru_cache(50000)
def short(options):
    data=[len(options)];base=0
    for Z,o,v,inside,opt in options:
        base+=Z
        lo=(inside&-inside).bit_length()-1
        hi=inside.bit_length()
        assert inside==(1<<hi)-(1<<lo)
        data.extend((o,v,lo,hi,len(opt)))
        for mask,K,c,amt in opt:
            assert 1<=len(K)<=2 and 1<=mask.bit_count()<=2
            a=(mask&-mask).bit_length()-1
            b=(mask^(1<<a)).bit_length()-1
            data.extend((a,b,K[0],K[1]if len(K)>1 else -1,c,amt))
    ans=run((I*len(data))(*data),len(data))
    assert ans>=0
    val=base+ans
    if '--auditsupport' in sys.argv:
        import weight100
        assert val==weight100.short(options)
    return val
