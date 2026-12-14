"""Short witness k=4, partial 4-overlap, h=4, n=22..31. Compile stairs.cpp first."""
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
    if lib.LLVMCreateMemoryBufferWithContentsOfFile(bytes(here/'stairs.bc'),ref(buf),ref(err)):raise RuntimeError(err.value)
    if lib.LLVMParseBitcode2(buf,ref(mod)):raise RuntimeError('bitcode')
    if lib.LLVMCreateJITCompilerForModule(ref(engine),mod,3,ref(err)):raise RuntimeError('jit')
    lib.LLVMGetFunctionAddress.restype=ct.c_uint64
    def get(f):
        ptr=lib.LLVMGetFunctionAddress(engine,f.encode())
        if not ptr:raise RuntimeError(f)
        return ptr
else:
    lib=ct.CDLL(str(here/'libstairs.so'))
    def get(f):return (f,lib)
I=ct.c_int

from functools import cache

from math import isqrt,gcd
from time import monotonic
if not __debug__:raise ValueError('Assertions required')
SCALE=1
@cache
def span(v,k,a,b):
 # Count intervals of length >=k on [0,v) that include both a<=b.
 if a<0 or b>=v or b<a:return 0
 return sum(max(0,v-max(b,i+k-1)) for i in range(a+1))
@cache
def offgrid(n,h,p,d,rr):
 v=(n-1-rr)//d+1;fl=(p-rr)//d
 return SCALE*span(v,h,fl,-((rr-p)//d))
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
def fee_tax(n,a,b):
    a,b=sorted((a,b))
    return max(v+sum(t*((a>=d)+(n-b>d))for d,t in l)for v,l in ideal(b-a))
@cache
def tax_table(n):
    return (I*(n*n))(*(fee_tax(n,a,b)if b>a else 0 for a in range(n)for b in range(n)))
@cache
def orders(g):
    return tuple(u for u in range(2, g+1) if g % u == 0)


@cache
def phi(u):
    return sum(gcd(i,u) == 1 for i in range(1,u+1))


def ideals(D):
    if not D:
        yield ()
        return
    v = D[-1]
    for E in ideals(D[:-1]):
        yield E
        if all(d in E for d in orders(v)[:-1]):
            yield E+(v,)


@cache
def mixed(t):
    return sum(len(orders(u)) == 1 for u in orders(t)) >= 2


def boundary(g,D):
    return tuple(t for t in orders(g) if t not in D and mixed(t)
                 and all(u in D for u in orders(t)[:-1]))


@cache
def width(V):
    """Largest number of pairwise coprime ratios from V."""
    if not V:
        return 0
    return max(width(V[:-1]), 1+width(tuple(i for i in V[:-1] if gcd(i,V[-1]) == 1)))


@cache
def chains(u):
    return ((u,),) + tuple(C+(u,) for d in orders(u)[:-1] for C in chains(d))


def coarse(N,g,D,t):
    """Return all K giving a strictly positive excess by the coarse test.
    t=1 for counting. The same calculation handles clipped cost t=2."""
    assert t in (1,2)
    if sum(len(orders(u)) == 1 for u in D) < 2:
        return {}
    b = t*len(boundary(g,D))
    I = 2+sum(map(phi,D))
    outside = {u:sum(phi(v) for v in D if u % v) for u in D}
    length = {u:1+(N-1)//(g//u) for u in D}
    cap = {h:min(2*t,(N-1-g)//(g//h)) for h in (1,)+D}

    @cache
    def ext(P, anchor):
        answer = 0
        for h,r in cap.items():
            w = width(tuple(u//h for u in P if u>h and u%h==0))
            if w:
                answer += r*w
                if anchor == 0 or (anchor > 0 and anchor % h):
                    answer -= r if h%2 else (r+1)//2
        return answer

    @cache
    def trial(P):
        return min((min(ext(tuple(u for u in P if u not in C),v)
                        for C in chains(v))-outside[v],v) for v in P)

    output = {}
    for K in range(3,N+1):
        B = K-t
        s = B+1
        least = max(I, s+(s+1)//3)
        slots = {u:max(least,s+outside[u]) for u in D if length[u] >= s}
        result = 0
        for V in sorted({least,*slots.values()}):
            if V>N:
                break
            P = tuple(u for u in slots if slots[u]<=V)
            while P:
                c,v = trial(P)
                result = max(result,b+min(c,ext(P,0)+B-I,ext(P,-1)+B-V))
                P = tuple(u for u in P if u!=v)
            result = max(result,b+B-V)
        if result:
            output[K] = result
    return output

@cache
def umbrella(n,c,x):
    a,b=sorted((c,x));g=b-a
    val=[0,0]
    # Upper bound for pure-trace rows with no mark through the anchors.
    for d in range(2,g+1):
        if g%d:continue
        k=0;y=d
        p=2
        while y>1:
            if not y%p:
                k+=1
                while not y%p:y//=p
            p+=1
        val[0]+=k*(a>=d);val[1]+=k*(b+d<n)
    if g<=1:return 0
    q=next(i for i in range(2,g+1)if g%i==0)
    while g%q==0:g//=q
    if g==1:return 0
    return sum(max(0,x-1)for x in val)
@lru_cache(60)
def fee(n):
    return (I*(n*n))(*(umbrella(n,x,y)if x<y else 0 for x in range(n)for y in range(n)))
def choose2(n):return n*(n-1)//2
def B(n):return choose2(n)+(n+3)//4
def cap(v):return 0 if v<4 else 1 if v==4 else (v+1)**2//4-6
def C(n):return sum(cap((n-1)//d+1)for d in range(2,(n+2)//3))

def nonordinary(n,h,c,p):
    ans=0
    for d in range(2,(n+2)//3):
        l=c//d;r=(n-1-c)//d
        if p<c:l,r=r,l
        q=abs(p-c)
        through=span(l+r+1,4,l,l+(q+d-1)//d)
        off=span(r,h,q//d-1,(q+d-1)//d-1)
        v=max(offgrid(n,h,p,d,i) for i in range(d) if i!=c%d)
        ans+=max(v,through+off)
    return ans
@cache
def clipped(n):
 a=(I*(n*n))()
 for g in range(1,n):
    for D in ideals(orders(g)):
       for k,v in coarse(n,g,D,2).items():
          if k<n:a[n*k+g]=max(v,a[n*k+g])
 return a
stair=ct.CFUNCTYPE(I,*([I]*6+[P,P,I,P,P]))(get("stair"))
def task(n,h,c,p,limit=1000000):
 goal=B(n)-C(n)+(C(n)-nonordinary(n,h,c,p))
 w=(I*80)()
 t=stair(n,h,c,p,goal,limit,fee(n),w,(C(n)-nonordinary(n,h,c,p)),tax_table(n),clipped(n))
 assert t>=-1
 return t,w[79],list(w[:7+p+1])

def trial(n,h,first=0,stride=1):
    assert 22<=n<=31 and h==4 and 0<=first<stride
    st=monotonic();ops=[];ct=0
    for c in range(first,(n+1)//2,stride):
        for p in range(n):
            t,k,w=task(n,h,c,p)
            print("PIV",n,h,c,p,t,k,round(monotonic()-st,2),flush=True)
            if t!=1:
                ops.append((c,p,t,k,w))
                if len(ops)<=8:print('OPEN',n,h,c,p,t,k,w,flush=True)
            ct+=k
        print('centre',n,h,c,ct,len(ops),round(monotonic()-st,2),flush=True)
    print('FAIL' if ops else 'CLEAR',n,h,first,stride,len(ops),ct,round(monotonic()-st,2),flush=True)
    return len(ops)
if __name__=='__main__':
    assert sys.argv[1:]
    residual=0
    for x in sys.argv[1:]:
        args=tuple(map(int,x.split(':')))
        residual+=trial(*args)
    raise SystemExit(int(bool(residual)))

