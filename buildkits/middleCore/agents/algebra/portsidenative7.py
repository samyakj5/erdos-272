"""Joint projection of losses on all active regular grids."""
from functools import lru_cache
from pathlib import Path
import ctypes,sys,platform,os
I=ctypes.c_int
U=ctypes.c_uint64
IP=ctypes.POINTER(U)
call=ctypes.CFUNCTYPE(I,*([I]*12+[ctypes.POINTER(I),IP]))
if sys.platform=='darwin':
    P=ctypes.c_void_p;ref=ctypes.byref
    lib=ctypes.CDLL(os.environ.get('LLVM_DYLIB','libLLVM.dylib'))
    arch='AArch64' if platform.machine() in ('arm64','aarch64') else 'X86'
    for part in ['TargetInfo','Target','TargetMC','AsmPrinter','AsmParser']:
        getattr(lib,'LLVMInitialize'+arch+part)()
    lib.LLVMLinkInMCJIT()
    lib.LLVMGetFunctionAddress.restype=U
    fp=bytes(Path(__file__).with_name('portside7.bc'))
    buf=P();mod=P();err=ctypes.c_char_p();ee=P()
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(fp,ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('Bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(ee),mod,3,ref(err)):raise RuntimeError(err.value)
    loc=lib.LLVMGetFunctionAddress(ee,b'portside7')
    if not loc:raise RuntimeError('portside7')
    native=call(loc)
else:
    lib=ctypes.CDLL(str(Path(__file__).parent/'libportside7.so'))
    native=call(('portside7',lib))
@lru_cache(450)
def filtered(n,a,t,o,z,e,q,hmax,held,low,high,p,shortcap):
    L=6
    assert 42<=n<=79 and 0<=o<=60 and min(a,t)>0 and a+t==n-o+1
    assert len(held)==(n-1)//6+1 and 0<=low<=high<=p and q>=0
    H=6*(o+1)
    out=(U*(72*(1+2*H)))()
    base=(I*14)(*held)
    count=native(n,hmax,a,t,o,z,e,min(n,q),low,high,p,shortcap,base,out)
    assert count>0,count
    slots={};masks={}
    for d in range(1,1+(n-1)//(L-1)):
        for i in (0,1):
            k=(d*2+i)*(1+2*H)
            slots[d,i+1]=out[k]
            masks[d,i+1]=tuple(out[k+1+2*j]+(out[k+2+2*j]<<64)for j in range(H))
    totals={d:tuple(out[(48+d)*(1+2*H)+i]for i in range(H))for d in range(1,1+(n-1)//(L-1))}
    return slots,masks,totals

