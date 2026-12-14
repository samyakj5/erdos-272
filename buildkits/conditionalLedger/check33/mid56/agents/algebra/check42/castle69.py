"""Exact ordinary overlap with the selected small prime residues; an extra direct board."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from castle11 import *
from math import prod
@cache
def alpha_part(n,p):
    b=width(n,p)
    if b<=3:return Fraction()
    return max(Fraction(hull(j+1),p**3*(j-1)-
                       sum((p*j-s-t)%2==0 for s in range(p)for t in range(p)))
               for j in range(3,b))
@cache
def profile(n,mod,r):
    primes=[p for p in PRIMES if mod%p==0]
    rate=1-alpha(n)+sum(alpha_part(n,p)for p in primes)
    unit=rate.denominator
    T=[]
    for l in range(n):
        row=[]
        for u in range(l+1,n):
            discount=sum(hull((u-l)//p+1)for p in primes if (l-r)%p==(u-r)%p==0)
            row.append(rate.numerator*hull(u-l+1)-unit*discount)
        T.append(tuple(row))
    return unit,tuple(T)
@lru_cache(2000)
def data(n,h,q,t,c,mod,r):
    unit,T=profile(n,mod,r)
    return unit,tuple(tuple((3*unit*q*int(v-l+1>=5 and (v-l+1>=h or l<=c<=v)),
                     3*T[l][v-l-1]+unit*t*pairs(l,v,c))
                     for v in range(l+1,n)) for l in range(n))
def mainboard(n,h,q,t,c,p,mod,r):
    unit,gains=data(n,h,q,t,c,mod,r)
    assert unit<10**40 and n<=119
    dp=[0]*n
    for l in range(n-1,-1,-1):
        previous=dp;dp=[-10**70]*n
        top=0 if l==n-1 else -10**70
        for j in range(n-1,l,-1):
            if previous[j]>top:top=previous[j]
            dp[j]=top
        dp[l]=top
        base=0
        for v,(add,pay) in enumerate(gains[l],l+1):
            base-=pay
            if l<=p<=v:base+=add
            dp[v]+=base
    return max(dp)//unit
@cache
def extra(n,d,j,h,q,t,c,p):
    rate=Fraction(int(d in PRIMES))
    x=(c-j)//d if c%d==j else -1
    return board(1+(n-1-j)//d,h,q,t,x,rate,(p-j)//d,(p-j+d-1)//d)
def audit69(n=69,h=11,q=45,t=39,mod=2,solo=None):
    assert mod==prod(p for p in PRIMES if mod%p==0)
    assert 22<=n<=90 and h==11 and q==45 and t==39
    costs=fees(n,h,q,t)
    base=3*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n))-reserve(n,q,t)
    best=(10**40,)
    for c,a in enumerate(costs):
        if solo and c!=solo[0]:continue
        price=base-a-t*(comb(n-1,2)-c//2-(n-1-c)//2-c)
        for p in range(n):
            if solo and p!=solo[1]:continue
            grids=[(d,[extra(n,d,j,h,q,t,c,p) for j in range(d)])for d in range(2,(n-1)//4+1)]
            common=sum(max(v)for d,v in grids if mod%d!=0)
            m=price-common
            for r in range(mod):
                pre=sum(v[r%d] for d,v in grids if mod%d==0)
                m1=mainboard(n,h,q,t,c,p,mod,r)
                gap=m-pre-m1
                best=min(best,(gap,c,p,r,m,pre,m1))
    return best
if __name__=='__main__':
    assert __debug__
    n=int(sys.argv[1])
    start=monotonic()
    out=audit69(n,mod=2)
    print('PASS' if out[0]>0 else 'OPEN',n,*out,monotonic()-start)
    if out[0]<=0:raise SystemExit(2)
