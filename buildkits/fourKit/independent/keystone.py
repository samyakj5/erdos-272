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
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'keystone.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libkeystone.so'))
    def get(f):return (f,lib)
I=ct.c_int

from functools import cache
from math import gcd
run=ct.CFUNCTYPE(I,*([I]*9+[P]))(get('keys'))
@cache
def ideal(g):
    ds=[i for i in range(2,g+1)if not g%i]
    primes=[q for q in ds if not any(q%d==0 for d in ds if d<q)]
    out=[]
    ph={d:sum(gcd(d,i)==1 for i in range(1,d+1)) for d in ds}
    for mask in range(1<<len(ds)):
        S={d for j,d in enumerate(ds)if mask>>j&1}
        ready={d for d in ds if all(t in S for t in ds if t<d and not d%t)}
        if not S<=ready:continue
        bonus=2*sum(sum(not d%q for q in primes)>=2 for d in ready-S)-sum(ph[d]for d in S)
        cost=[]
        for d in [1]+list(S):
            k=sum(d*q in S for q in primes)
            if k:cost.append((g//d,2*k-1))
        out.append((bonus,cost))
    return out
@cache
def tax(n,a,b):
    a,b=sorted((a,b))
    return max(v+sum(t*((a>=d)+(n-b>d))for d,t in l)for v,l in ideal(b-a))
@lru_cache(220000)
def rates(n,c,p,l,r,z,e,minimum):
    out=(I*n)()
    if run(n,c,p,l,r,z,e,3,minimum,out):raise ValueError
    return tuple((out[x]+tax(n,c,x),x)for x in range(n)if x!=c)
def star(n,c,h,p,l,r,z,e,minimum=3,debug=False):
    v=sorted(rates(n,c,p,l,r,z,e,minimum),reverse=True)[:h]
    val=sum(n-2-i+min(q,n-2-i)for i,(q,x)in enumerate(reversed(v)))
    if debug:print(p,l,r,val,v,flush=True)
    return val
if __name__=='__main__':
    import time
    a=time.monotonic()
    for n,c,h,o,z,e,k in [(50,4,11,6,11,57,5),(42,1,7,4,18,45,3),(51,6,11,4,75,55,2)]:
        A=(n-o+1-k)//2
        for x in range(o+1):
            star(n,c,h,A-1+x,x,n-1-o+x,z,e,debug=True)
    print('seconds',time.monotonic()-a)

