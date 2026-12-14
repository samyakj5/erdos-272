"""Native loader for six independently cached price lists."""
from functools import lru_cache
from pathlib import Path
import ctypes,sys,platform,os
I=ctypes.c_int
U=ctypes.c_uint64
IP=ctypes.POINTER(U)
call=ctypes.CFUNCTYPE(I,*([I]*12+[IP]))
if sys.platform=='darwin':
    P=ctypes.c_void_p;ref=ctypes.byref
    lib=ctypes.CDLL(os.environ.get('LLVM_DYLIB','/opt/homebrew/opt/llvm/lib/libLLVM.dylib'))
    arch='AArch64' if platform.machine() in ('arm64','aarch64') else 'X86'
    for part in ['TargetInfo','Target','TargetMC','AsmPrinter','AsmParser']:
        getattr(lib,'LLVMInitialize'+arch+part)()
    lib.LLVMLinkInMCJIT()
    lib.LLVMGetFunctionAddress.restype=U
    fp=bytes(Path(__file__).with_suffix('.bc'))
    buf=P();mod=P();err=ctypes.c_char_p();ee=P()
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(fp,ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('Bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(ee),mod,3,ref(err)):raise RuntimeError(err.value)
    loc=lib.LLVMGetFunctionAddress(ee,b'project6')
    if not loc:raise RuntimeError('project6')
    native=call(loc)
else:
    lib=ctypes.CDLL(str(Path(__file__).parent/'libanchorage6.so'))
    native=call(('project6',lib))
import tidecluster6
tidecluster6.native=native
