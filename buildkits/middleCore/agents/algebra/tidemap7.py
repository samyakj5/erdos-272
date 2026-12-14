"""Combined projections on steps one, two and three using the same core."""
from bluewater import *
from pathlib import Path
import ctypes,sys
I=ctypes.c_int
U=ctypes.c_uint64
IP=ctypes.POINTER(U)
call=ctypes.CFUNCTYPE(I,*([I]*9+[IP]))
if sys.platform=='darwin':
    from accel_sharp import lib,P,ref
    fp=bytes(Path(__file__).with_suffix('.bc'))
    buf=P();mod=P();err=ctypes.c_char_p();ee=P()
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(fp,ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('Bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(ee),mod,3,ref(err)):raise RuntimeError(err.value)
    loc=lib.LLVMGetFunctionAddress(ee,b'project7')
    if not loc:raise RuntimeError('project7')
    native=call(loc)
else:
    lib=ctypes.CDLL(str(Path(__file__).parent/'libtidemap7.so'))
    native=call(('project7',lib))
@lru_cache(240)
def filtered(n,L,a,t,o,z,q,m2,m3):
    assert 42<=n<=79 and 0<=o<=60 and min(a,t)>0 and a+t==n-o+1
    H=6*(o+1)
    out=(U*(32*(1+2*H)))()
    count=native(n,L,a,t,o,z,min(n,q),m2,m3,out)
    assert count>0,count
    slots={};masks={}
    for d,v,j,b,W,W2 in crochet.slot_parameters(n,n,L):
        for i,w in enumerate((W,W2)):
            k=(d*2+i)*(1+2*H)
            slots[d,w]=out[k]
            masks[d,i+1]=tuple(out[k+1+2*j]+(out[k+2+2*j]<<64)for j in range(H))
    return slots,masks
@lru_cache(20000)
def charged(n,L,h,A,o,z,e,w,q,a,t,m):
    cap,mask=filtered(n,L,a,t,o,z,q,*m)
    before=crochet.single
    revise=crochet.revised
    def cell(n,a,t,o,z,e,d,L,W,w):
        return min(cap[d,W],before(n,a,t,o,z,e,d,L,W,w))
    def refined(start,actual,cut,edges,E,n,L,dbg):
        joints=[]
        for x,y,c in crochet.edges(n,L):
            joint=max((u|v).bit_count()for u,v in zip(mask[x],mask[y]))
            val=actual[x]+actual[y]-joint-c-cut[x]-cut[y]
            if val>0:joints.append((val,x,y))
        delta={(x,y):score for score,x,y in edges}
        for score,x,y in joints:delta[x,y]=max(score,delta.get((x,y),0))
        return revise(start,actual,cut,[(v,x,y) for (x,y),v in delta.items()],E,n,L,dbg)
    crochet.single=cell
    crochet.revised=refined
    tok=bramble._current.set(q)
    loc=undertow._rebate.set((h,o,z,w,e,a,t))
    try:return bramble.orig_grid.__wrapped__(n,L,h,A,o,z,e,w,q,a,t,0,INF)
    finally:
        crochet.single=before
        crochet.revised=revise
        bramble._current.reset(tok)
        undertow._rebate.reset(loc)
def projected7(X,l,m):
    n=X.B.N
    G=X.G
    A=max(0,nr.S.m(n)-G.D//4+3)
    return charged(n,l,X.B.H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,m)
