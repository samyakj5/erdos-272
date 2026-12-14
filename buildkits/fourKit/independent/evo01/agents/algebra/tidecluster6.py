"""Auxiliary combined projection for classes of core lengths five and six."""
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
    lib=ctypes.CDLL(str(Path(__file__).parent/'libtidecluster6.so'))
    native=call(('project6',lib))
@lru_cache(450)
def filtered(n,L,a,t,o,z,q,m2=10000,m3=10000,threshold=6,hmax=6,e=10000):
    assert 42<=n<=91 and 0<=o<=60 and min(a,t)>0 and a+t==n-o+1 and 5<=L<=7 and threshold in (6,7)
    H=6*(o+1)
    out=(U*(72*(1+2*H)))()
    count=native(n,hmax,threshold,L,a,t,o,z,e,min(n,q),m2,m3,out)
    assert count>0,count
    slots={};masks={}
    for d in range(1,1+(n-1)//(L-1)):
        for i in (0,1):
            k=(d*2+i)*(1+2*H)
            slots[d,i+1]=out[k]
            masks[d,i+1]=tuple(out[k+1+2*j]+(out[k+2+2*j]<<64)for j in range(H))
    totals={d:tuple(out[(48+d)*(1+2*H)+i]for i in range(H))for d in range(1,1+(n-1)//(L-1))}
    return slots,masks,totals

@lru_cache(5000)
def charged(n,L,h,A,o,z,e,w,q,a,t,H,threshold,m2,m3,dbg=False):
    import band104,band106
    tool=band106 if h>=8 and w+o==n==a+t-1+o and o<=13 and 4<=L<=6 else band104
    cap,mask,totals=filtered(n,L,a,t,o,z,q,m2,m3,threshold,H,e)
    W={};E={};sep={}
    for d,v,j,b,W1,W2 in tool.slot_parameters(n,n,L):
        assert W1!=W2
        sep[d]=n-w+tool.separator(w,A,d)
        for i,wi in enumerate((W1,W2),1):
            W[d,wi]=cap[d,i]
            E[d,i]=min(tool.active(wi,o,z,n),tool.S.eligible(n,tool.S.m(n)-A,wi))
    before=tool.single;oldedges=tool.edges
    def single(n,a,t,o,z,e,d,L,c,w):
        return min(W[d,c],before(n,a,t,o,z,e,d,L,c,w))
    def edges(n,L):
        for x,y,c in oldedges(n,L):
            joint=max((u|v).bit_count()for u,v in zip(mask[x],mask[y]))
            old=min(sep[y[0]],max(E[x],E[y]))
            yield x,y,c-max(0,old-joint)
    tool.single=single;tool.edges=edges
    try:fee=tool.chargegrid.__wrapped__(n,L,H,A,o,z,e,w,q,a,t,0,tool.INF,dbg,h)
    finally:tool.single=before;tool.edges=oldedges
    tool=band104
    source=tool.slot_parameters
    entries=source(n,n,L)
    before=tool.single;oldedges=tool.edges
    tool.single=single;tool.edges=lambda *args:()
    by={}
    try:
        for row in entries:
            tool.slot_parameters=lambda *args:(row,)
            by[row[0]]=tool.chargegrid.__wrapped__(n,L,H,A,o,z,e,w,q,a,t,0,tool.INF,False,h)
    finally:tool.single=before;tool.edges=oldedges;tool.slot_parameters=source
    value=max(sum(min(x,y)for x,y in zip(by.values(),row))for row in zip(*(totals[d] for d in by)))
    if dbg:print('new',fee,value,list(by.values()))
    return min(fee,value)
def cap(X,L,H,threshold,m2=10000,m3=10000,dbg=False):
    import band104
    n=X.B.N;G=X.G;h=X.B.H if H<X.B.H else 0
    assert H in (X.B.H,X.B.K)
    assert min(X.A,X.T)>=1 and X.A+X.T+G.hi==n+1
    A=max(0,band104.S.m(n)-G.D//4+3)
    return charged(n,L,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,H,threshold,m2,m3,dbg)
