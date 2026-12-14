"""Upper bounds for noninterval members by arm traces, n up to 63."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
if sys.platform=='darwin':
    lib=ct.CDLL(os.environ.get('LLVM_DYLIB','libLLVM.dylib'))
    arch='AArch64' if platform.machine() in ('arm64','aarch64') else 'X86'
    for part in ['TargetInfo','Target','TargetMC','AsmPrinter','AsmParser']:
        getattr(lib,'LLVMInitialize'+arch+part)()
    lib.LLVMLinkInMCJIT()
    buf=P();mod=P();err=ct.c_char_p();engine=P()
    ref=ct.byref
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'gridcap.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libgridcap.so'))
    def get(f):return (f,lib)
I=ct.c_int



if not __debug__:raise RuntimeError('Run without -O')
_run=ct.CFUNCTYPE(I,*(I,)*12,P,I,P)(get("tracebound"))
def fixed(n,p,A,T,Z,E,Q=None,m=3,d=6,reserve=0,goal=None,force=(),mod=1,report=False):
    """Upper bound for rows outside the measured intervals.

    p and forced anchors are zero-based. A,T are positive lower arm
    lengths including p on each side. Z,E,Q are upper bounds on the
    three deficits z,e,z+e. An integer result is a proved bound on
    nonintervals of size >=d PLUS the stated reserve. None gives no
    information. To count all unmeasured members, the reserve must
    cover every unmeasured member of size <d. See README for details.
    """
    if Q is None:Q=Z+E
    if goal is None:goal=n*(n-1)//2+(n+3)//4
    assert all(type(x) is int for x in (n,p,A,T,Z,E,Q,m,d,reserve,goal,mod))
    assert 3<=n<=63 and 0<=p<n and 1<=A<=p+1 and 1<=T<=n-p
    assert 0<=min(Z,E,Q) and max(Z,E,Q)<=2*n*n and 3<=m<=d<=n
    assert 1<=mod<=60 and 0<=reserve<=n*n and goal<=12000
    force=tuple(force)
    assert all(type(x) is int and type(h) is int and 0<=x<n and 1<=h<=n for x,h in force)
    assert len(force)<=n
    if goal<reserve or n+1-A-T>8:return None
    req=(I*(2*len(force)))(*(y for t in force for y in t))
    res=0
    for r in range(mod):
       data=(I*1)()
       w=_run(n,p,A,T,Z,E,Q,goal-reserve,m,d,mod,r,req,len(force),data)
       assert w>=0
       if report:print('GRID',n,p,A,T,Z,E,Q,m,d,reserve,goal,mod,r,'rows',data[0],'colors',w,flush=True)
       if w+reserve>goal:return None
       res=max(res,w)
    return res+reserve

def cap(n,o,a,Z,E,Q=None,m=3,d=6,reserve=0,goal=None,mod=1,report=False):
    """Max over all pivot positions with given exterior and arm imbalance.

    Use reflection to put the shorter arm on the left. This function
    makes no assumption about positions of anchors.
    """
    assert all(type(x) is int for x in (n,o,a)) and 0<=o<n and 0<=a<n-o
    assert (n+1-o-a)%2==0
    if o>8:return None
    A=(n+1-o-a)//2
    best=0
    for p in range(A-1,A+o):
       b=fixed(n,p,A,A+a,Z,E,Q,m,d,reserve,goal,(),mod,report)
       if b is None:return None
       best=max(best,b)
    return best

def trial(n,o,a,z,e,m=3,d=6,reserve=None,mod=1):
    if reserve is None:reserve=n+7
    A=(n+1-o-a)//2
    s=A*(A+a)-z-e
    assert s>0
    goal=n*(n-1)//2+(n+3)//4-s
    result=cap(n,o,a,z,e,m=m,d=d,reserve=reserve,goal=goal,mod=mod,report=True)
    print('PASS' if result is not None else 'OPEN',n,o,a,z,e,m,d,reserve,mod,goal,result,flush=True)
    return result is not None
if __name__=='__main__':
    assert len(sys.argv)>1
    ok=[trial(*map(int,arg.split(':'))) for arg in sys.argv[1:]]
    if not all(ok):raise SystemExit(1)
