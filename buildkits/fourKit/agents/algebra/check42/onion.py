"""Verify the minimum-five weighted clique certificate."""
from functools import lru_cache
from pathlib import Path
import ctypes,sys,platform,os
I=ctypes.c_int
U=ctypes.c_uint64
IP=ctypes.POINTER(I)
call=ctypes.CFUNCTYPE(I,*([I]*3+[IP]))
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
    loc=lib.LLVMGetFunctionAddress(ee,b'scaffold')
    if not loc:raise RuntimeError('scaffold')
    native=call(loc)
else:
    lib=ctypes.CDLL(str(Path(__file__).parent/'libonion.so'))
    native=call(('scaffold',lib))



from time import monotonic
if __name__=='__main__':


    n,p,c,d,thr,cap=map(int,sys.argv[1:])
    start=monotonic()
    out=(I*259)();out[0]=thr;out[1]=c;out[2]=d
    ok=native(n,p,cap,out)
    print("PASS"if ok==1 else "FAIL",n,p,c,d,ok,[x for x in out if x],round(monotonic()-start,3),flush=True)
