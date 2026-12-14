"""Integer checks for regular-avoiders.md, independent of any stored data."""
import sys
from pathlib import Path
from functools import cache
from itertools import combinations
from math import gcd, isqrt, prod
sys.path.insert(0, str(Path(__file__).resolve().parent))
from blocked_certificate import choose2 as C2, full_cap, target, families, data, tail
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run with Python assertions enabled")

# Values of u specify the weight lambda=u/100.
SCALES=(105,115,120)
SMALL=75
NEG=-10**9
PRIMES=[p for p in range(2,641) if all(p%i for i in range(2,isqrt(p)+1))]

def f(k,n):
    if n<k:return 0
    if n<=2*k-3:return C2(n-k+2)
    return (n+1)**2//4-C2(k)

def check_start(n,k):
    N=n-1
    return C2(N)-C2(N-k)+k+full_cap(n)>target(n)

def rhs(n,k,u,s):
    N=n-1
    return u*(n+N//4-s+1)+(u-100)*C2(N-k)

# Prefix sums of coprimality.
P=[[0]*101 for _ in range(101)]
for i in range(1,101):
    for j in range(1,101):
        P[i][j]=P[i-1][j]+P[i][j-1]-P[i-1][j-1]+int(gcd(i,j)==1)

def prim(l,r):
    return (P[l][l]+P[r][r]-int(l>0)-int(r>0))//2+P[l][r]

def seg(a,b):
    # Primitive pairs on [a+1,b].
    return (P[a][a]+P[b][b]-2*P[a][b])//2

@cache
def idle(l,r,u):
    if l<0 or r<0:return 0
    raw=(l+1)*(r+1)-1-int(l>0)-int(r>0)
    return max(u*raw-100*prim(l,r),idle(l-1,r,u),idle(l,r-1,u))

@cache
def idle_max(w,u):
    if w>SMALL and u==105:return 330
    assert w<=100
    return max(idle(l,w-l,u) for l in range(w+1))

@cache
def through(l,r,g,u):
    # All through intervals must reach g. Entries indexed by upper extent.
    return (NEG,)*g+tuple(max(
        u*((j+1)*(v-g+1)-int(g==1))-100*prim(j,v)
        for j in range(l+1)) for v in range(g,r+1))

def windows(l,r,p,g,u):
    # Yield (q, alpha, beta, weighted excess) for fixed p and required
    # reach g of the through intervals.  Coarse estimate allows g=p.
    assert 1<=p<=g<=r
    M=through(l,r,g,u)
    prefix=NEG
    for q in range(g,r+1):
        prefix=max(prefix,M[q])
        for alpha in range(1,p+1):
            a=p-alpha
            first=seg(alpha-1,p-1)
            add=max(0,prefix+100*first)
            for beta in range(q,r+1):
                b=beta-q
                cross=P[p-1][beta]-P[p-1][q]-P[alpha-1][beta]+P[alpha-1][q]
                active=first+seg(q,beta)+cross
                add=max(add,M[beta]+100*active)
                yield q,alpha,beta,u*(a+1)*(b+1)-100*active+add

@cache
def profiles(u):
    # Simultaneous upper bounds for all r,k up to SMALL.
    a=[[0]*(SMALL+2) for _ in range(SMALL+1)]
    for p in range(1,SMALL+1):
        for q,alpha,beta,x in windows(SMALL,SMALL,p,p,u):
            upper=min(q-alpha+1,beta-p+1)
            a[beta][upper]=max(a[beta][upper],x)
    for r in range(1,SMALL+1):
        for k in range(SMALL,0,-1):
            a[r][k]=max(a[r][k],a[r][k+1],a[r-1][k])
    return a

@cache
def step(r,k,u,free):
    # The bound includes steps with no avoiding members.
    if r<k:return free
    if r<=SMALL:pay=profiles(u)[r][k]
    else:
        assert u==105
        pay=4080+100*sum(p<=r//2 for p in PRIMES)
    return max(free,min(free+u*f(k,r),pay))

def blockers(n,k,M,R=None):
    N=n-1
    ds,odd,even=data(M,N//(k-1))
    if R is None:
        lo=lambda q:max(0,n//q-1)
        hi=lambda q:N//q
    else:
        lo=hi=lambda q:R//q+(N-R)//q
    D=sum(C2(lo(q)) for q in odd)-sum(C2(hi(q)) for q in even)
    H=sum(hi(v*z)*hi(w*z) for v,w,z in combinations(M,3))
    return ds,100*(H-D)

def coarse(n,k):
    N=n-1
    for u in SCALES if N<=SMALL else (105,):
        cost=[0]+[step(N//d,k,u,idle_max(N//d,u)) for d in range(1,N//2+1)]
        total=sum(cost)
        goal=rhs(n,k,u,k)
        if total>=goal: continue
        for M in families(N//(k-1)):
            ds,h=blockers(n,k,M)
            if total+h+sum(u*f(k,1+N//d)-cost[d] for d in ds)>=goal:
                break
        else:return True
    return False

@cache
def residues(d,M):
    # Offset z has the prescribed first different prime powers from zero.
    g=d
    for q in M:
        if d%q==0:
            p=next(v for v in PRIMES if q%v==0)
            while g%q==0:g//=p
    return [z for z in range(1,d) if gcd(z,d)==g]

def unaligned(n,R,k,M,d,pivot=None,x=0,y=0):
    L=n-1-R
    best=0
    for z in residues(d,M):
        if x and (x%d!=z or y%d!=z):continue
        l,r=(L+z)//d,(R-z)//d
        if pivot is None:count=f(k,l+r+1)
        else:
            a=(pivot-z)//d
            b=(max(pivot,y)-z+d-1)//d
            count=sum(max(0,r-max(i+k-1,b)+1) for i in range(-l,a+1))
        best=max(best,count)
    return best

def orient(n,k,R,M):
    N=n-1;L=N-R
    ds,h=blockers(n,k,M,R)
    U={d:unaligned(n,R,k,M,d) for d in ds}
    if any(not U[q] for q in M):return True
    s=min(k,1+(R-1)//prod(M))
    for u in SCALES:
        total=h+u*sum(U.values())
        total+=sum(step(R//d,k,u,idle(L//d,R//d,u)) for d in range(1,N//2+1) if d not in U)
        if total<rhs(n,k,u,s):return True
    return False

@cache
def local_windows(l,r,g,u):
    # Maxima by extreme starts p and ends q, conditioned on the pivot reach.
    out=[]
    for p in range(1,g+1):
        cost=[NEG]*(r+1)
        for q,a,b,x in windows(l,r,p,g,u):
            cost[q]=max(cost[q],x)
        for q in range(g,r+1):
            out.append((p,q,cost[q]))
    return out

@cache
def local_bill(l,r,h,g,k,B,u,lo):
    # B consists of the residual blocker moduli on this grid.
    if g>r:return 0
    assert 0<=h<=g<=r
    m=max(0,max(through(l,r,g,u)))
    if r<k or h==0:return m
    for p,q,x in local_windows(l,r,g,u):
        if p>h or q<max(k,lo) or r-p+1<k:continue
        if x<=m:continue
        # [i,j] with j-i+1<k cannot occur or receive an outer payment.
        # Its predecessor and successor are in the active ranges.
        for i in range(q-k+2,p+1):
            for j in range(q,i+k-1):
                t=gcd(i-1,j+1)
                pay=t==1 or any(t%v==0 for v in B) or (i,j)==(3,5)
                x-=u-100*int(pay)
        m=max(m,x)
    return m

def pivot_ok(n,k,R,M,pivot,s,x=0,y=0):
    # Optional x,y are the extremal off-center endpoints of rooted pairs.
    N=n-1
    L=N-R
    ds,h=blockers(n,k,M,R)
    U={d:unaligned(n,R,k,M,d,pivot,x,y) for d in ds}
    if any(not U[q] for q in M):return True
    for u in (115,120,130,140,105,150,100):
        total=h+u*sum(U.values())
        for d in range(1,N//2+1):
            if d in U:continue
            B=tuple(q//gcd(q,d) for q in M)
            limit=0 if x%d or y%d else pivot//d
            total+=local_bill(L//d,R//d,limit,(pivot+d-1)//d,k,B,u,y//d)
        if total<rhs(n,k,u,s):return True
    return False

def pivot_pass(n,k,R,M):
    gap=prod(M)
    s=min(k,1+(R-1)//gap)
    for pivot in range(1,R+1):
        if pivot_ok(n,k,R,M,pivot,s):continue
        assert pivot_ok(n,k,R,M,pivot,0),(n,k,R,M,pivot,0)
        for x in range(pivot,R+1):
            for y in range(x,R+1,gap):
                count=min(k,1+(y-x)//gap)
                assert pivot_ok(n,k,R,M,pivot,count,x,y),(n,k,R,M,pivot,x,y)

def analytic():
    # Sufficient bounds for N >= 399. All decimals in the proof are exact.
    assert sum(Q(1,j*j) for j in range(1,7))+Q(1,6)<Q(5,3)
    assert sum(Q(1,j) for j in range(1,200))<6
    assert Q(5,12)+Q(1,400)+Q(1,17)+Q(8,399)+Q(1,399**2)<Q(1,2)
    assert sum(Q(1,j) for j in range(1,17))<=Q(17,5)
    for M in families(16):
        ds,_,_=data(M,16)
        a,b=tail(M,16)
        a-=sum(Q(1,80*d*d) for d in ds)
        b+=-1+Q(1,max(M))-sum(Q(1,20*d) for d in ds)
        assert a>0 and 399*a+b>=0,M
    def diff(N):
        lhs=16*Q(204,5)+8+(Q(17,20)+Q(9,16))*N
        rhs=Q(21,20)*(Q(3,4)*N-1)+Q(1,40)*(Q(N,2)-1)*(Q(N,2)-2)
        return rhs-lhs
    assert diff(400)>diff(399)>0
    print("Verified analytic estimates for n >= 400.")

def finite():
    A=B=J=0
    for n in range(5,400):
        N=n-1
        for k in range(3,(n+1)//2+1):
            if not check_start(n,k):continue
            assert N//(k-1)<=21
            A+=1
            if coarse(n,k):continue
            B+=1
            assert N<=SMALL
            for M in [()]+families(N//(k-1)):
                for R in range(k,n):
                    if orient(n,k,R,M):continue
                    J+=1
                    pivot_pass(n,k,R,M)
    print("Finite cases tested",A,"requiring orientation",B,"requiring pivot",J)

if __name__=='__main__':
    analytic()
    finite()
