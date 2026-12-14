"""Inputs to priority.go for the induced second-threshold argument in priority.md."""
import sys
from pathlib import Path
from functools import cache
from math import comb, gcd
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here),str(here.parent/'pairs')]
from crosscuts import slots
from below import Q, goal, M, m, bnd, lower, medium
from strong import charges12
from tworoot import virtual, missing, pool, width, P
from shortboard import triple

if not __debug__:
    raise RuntimeError('Run with assertions enabled')

@cache
def second_pair(n):
    """Maximum J_2(g) of plus.md on the n-position board."""
    primes=[p for p in range(2,n) if all(p%d for d in range(2,p))]
    peak=0
    for g in range(2,n):
        divisors=[d for d in range(2,g+1) if g%d==0]
        factors={u:[p for p in primes if u%p==0] for u in divisors}
        phi={u:sum(gcd(j,u)==1 for j in range(1,u)) for u in divisors}
        def visit(i,D,bd,used):
            nonlocal peak
            if i==len(divisors):
                value=2*bd-used
                for r in D:
                    count=sum(r*p in D for p in primes)
                    if count==0:continue
                    f=[0,1,1+int(r%2==1)]
                    s=min(4,(n-1-g)//(g//r))
                    value+=count*s-min(f[x]+f[s-x] for x in range(max(0,s-2),min(2,s)+1))
                peak=max(peak,value)
                return
            u=divisors[i]
            if all(u//p in D for p in factors[u]):
                visit(i+1,D|{u},bd,used+phi[u])
                visit(i+1,D,bd+int(len(factors[u])>1),used)
            else:visit(i+1,D,bd,used)
        visit(0,{1},0,0)
    return peak

@cache
def budget(n,D):
    A=m(n)-D
    cut=virtual(n)
    cov=cut
    if A:
        def f(w):
            B=comb(w,3)-missing(w,m(w)-A)
            return B+max(0,cut-min(pool(w),B*7//40))
        cov=max(cut,min(f(w) for w in range(width(A),n+1)))
    return comb(n,3)-cov

@cache
def rebate(n,k,v):
    """Largest amount that short progressions through both roots can recover."""
    acc=[0]*n
    for d in range(2,(n-1)//2+1):
        T=bnd(n,d)
        for u in range(1,min(k-1,T)):
            acc[u*d]+=sum((v-(i-2 if d in P and v else 0) if v else 1)*min(i-u,T-i+1)
                          for i in range(max(3,u+1),min(T+1,k)))
    return max(acc)

@cache
def inevitable(n,k):
    val=sum(sum(min(i,T-i+1) for i in range(3,min(T+1,k)))
            for T in (bnd(n,d) for d in range(2,(n-1)//2+1)))
    return val-rebate(n,k,0)

def generate(n,h,step):
    assert 150<=n<=209 and 13<=h<=15 and step>0
    q=Q[h]
    s=bnd(n,2)-2
    R=comb(n-1,2)-comb(n-1-h,2)
    J=goal(n)-M(n)-R
    L=max(n-1,lower(n,h))
    assert q>=s>0
    err=second_pair(n)
    prev=0
    for d in range(0,m(n)+1,step):
        D=min(m(n),d+step-1)
        W=slots(n,h,D)
        cost=(q-comb(h-1,2)+(h-1)//2)*W+charges12(n,h,D)
        if medium.uncovered(n,m(n)-D)+cost<q*(L+1):continue
        B=budget(n,D)+cost
        k=3
        for i in range(4,h+1):
            t=i-2
            bound=t*t*(n-i)
            bound=min(bound,(bound+err*t*t+W)//2)
            if bound<=max(L,J+d+inevitable(n,k)):k=i
        p=triple(1)[k][1]
        p2=min(triple(2)[k][2],comb(k-1,2)-(k-1)//2)
        assert 1<=p<s<=q
        def target(v):
            def charge(r,fee):
                upper=B+fee-(q-v)*(L+1)-v*(J+d+1)-r*R+(r-1)*(n-2)
                if upper<0:return 0
                return upper*v//(v-r)+1+rebate(n,k,v)
            val=charge(p,0)
            if p<p2<v:
                val=min(val,charge(p2,medium.surcharge(n,k,m(n)-D,p2)))
            return val
        a,b=target(q),target(s)
        if min(a,b)<=0:continue
        if k!=prev:
            if prev:print('end')
            prev=k
            print('start',n,h,q,s,0,m(n),k)
        print('box',d,D,a,b)
    if prev:print('end',flush=True)

if __name__=='__main__':
    if len(sys.argv)==1:raise ValueError('Give at least one range')
    for z in sys.argv[1:]:
        n0,n1,k0,k1,step=map(int,z.split(','))
        assert n0<=n1 and k0<=k1
        for n in range(n0,n1+1):
            for h in range(k0,k1+1):generate(n,h,step)
