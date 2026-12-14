"""Optional exact integer replacements for the phase masks and grid envelopes."""
from pathlib import Path
import sys,ctypes,os,platform
from functools import lru_cache
sys.path.insert(0,str(Path(__file__).resolve().parent))
I=ctypes.c_int
IP=ctypes.POINTER(I)
if sys.platform=='darwin':
    P=ctypes.c_void_p
    lib=ctypes.CDLL(os.environ.get('LLVM_DYLIB','libLLVM.dylib'))
    arch='AArch64' if platform.machine() in ('arm64','aarch64') else 'X86'
    for part in ['TargetInfo','Target','TargetMC','AsmPrinter','AsmParser']:
        getattr(lib,'LLVMInitialize'+arch+part)()
    lib.LLVMLinkInMCJIT()
    buf=P();mod=P();err=ctypes.c_char_p();engine=P()
    ref=ctypes.byref
    bc=bytes(Path(__file__).with_name('phasefast.bc'))
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bc,ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError(err.value)
    lib.LLVMGetFunctionAddress.restype=ctypes.c_uint64
    def bind(name,n):
        addr=lib.LLVMGetFunctionAddress(engine,name.encode())
        if not addr:raise RuntimeError(name)
        return ctypes.CFUNCTYPE(I,*([I]*n),IP)(addr)
else:
    lib=ctypes.CDLL(str(Path(__file__).with_name('phasefast.so')))
    def bind(name,n):
        return ctypes.CFUNCTYPE(I,*([I]*n),IP)((name,lib))
tops=bind('masks',6)
stairs=bind('stairs',5)

@lru_cache(24000)
def board(n,L,A,B,z,e):
    out=(I*200)()
    assert tops(n,L,A,B,z,e,out)==1
    return out

def fast(n,L,d,A,B,z,e):
    out=board(n,L,A,B,z,e)
    return out[2*d],out[2*d+1]

@lru_cache(200000)
def field(n,o,z,L,j,d,m):
    vals=[]
    for D,rem,items in flank.pre(n,L,j,d,m):
        c=stairs(n,o,z,len(items)//5,rem,ctypes.cast(items.buffer_info()[0],IP))
        assert c>=0
        if '--audit' in sys.argv:assert c==flank.reference(n,o,z,items,rem)
        vals.append((D,c))
    return tuple(vals)

def install():
    global flank
    import band94,flank
    band94.reach=fast
    flank.fieldcap=field

def check(limit):
    from random import Random
    from phaseband4 import reach
    r=Random(282858)
    tally=groups=0
    for _ in range(limit):
        n=r.randint(52,91);L=r.randint(4,9)
        A=r.randint(1,n//2);B=r.randint(A,n+1-A)
        z=r.randint(0,(A-1)*(B-1));e=r.randint(0,A*B-z)
        for d in range(1,(n-1)//(L-1)+1):
            p=(n,L,d,A,B,z,e)
            assert fast(*p)==reach(*p),(p,fast(*p),reach(*p))
            tally+=1
        h=r.randint(4,7)
        j=r.randint(1,h)
        d=r.randint(2,min(9,(n-1)//(h-1)))
        m=r.randint(0,30)
        o=r.randint(0,n-1)
        args=(n,o,z,h,j,d,m)
        assert field(*args)==flank.fieldcap(*args),args
        groups+=1
    print('Verified',tally,'mask pairs and',groups,'envelopes.')
if __name__=='__main__':
    assert __debug__
    import delta70,flank
    check(int(sys.argv[1]))
