"""Threshold five from interval hulls on every progression grid.
Run from agents/algebra via python3 -IB check42/fullcastle.py
"""
from pathlib import Path
import sys
here=Path(__file__).resolve().parent
sys.path[:0]=[str(here),str(here.parent/'check60'),str(here.parent)]
from itertools import combinations
from fractions import Fraction
from math import gcd,comb
from functools import cache,lru_cache
from time import monotonic
from axis6 import missing,shapes,isap
from tables import TABLES
from fabric2 import norm,private,pack,price
from figaudit import charges

PRIMES=(2,3,5,7,11,13,17,19,23,29,31)
def width(n,d):return 1+(n-1)//d
def net(b):return comb(b,3)-(b-1)**2//4
def hull(i):return i-2-i%2
def overlaps(n):
    return sum(net(width(n,p*q)) for p,q in combinations(PRIMES,2))
@cache
def alpha(n):
    v=Fraction()
    for p in PRIMES:
        if width(n,p)<=3:continue
        v+=max(Fraction(hull(j+1),p**3*(j-1)-
                       sum((p*j-s-t)%2==0 for s in range(p)for t in range(p)))
               for j in range(3,width(n,p)))
    assert 0<=v<1
    return v

@cache
def labels10():
    F={}
    assert min(sum(gcd(x,y)<=a for x,y in combinations(range(a+1,a+13),2))for a in range(1,13))>=36
    for m in (10,11,12):
        L=m-1
        for y in tuple(-j for j in range(1,L))+tuple(Fraction(2*j+1,2)for j in range(1,L)):
            P=norm(tuple(range(1,L+1))+(y,))
            val=36-private(P)
            if val>0:
                for Y in P,tuple(P[-1]-x for x in reversed(P)):F[Y]=val
    return pack(F)

@cache
def five():return charges(5)
@cache
def quanta(h,q,t):
    assert 6<=h<=10 and q==comb(h-1,2) and t==q-6
    D=set()
    for m in range(5,h):D.update(shapes(m,2))
    for Y in five():
        for c in Y:D.add(tuple(x-c for x in Y))
    data=[]
    for Y in D:
        delta=3*(q-private(Y))-t*sum(1 for _ in missing(set(Y)))
        if delta>0:data.append((Y,delta))
    data.sort(key=lambda r:(-r[1],r[0]))
    graph=[]
    for i,(Y,w)in enumerate(data):
        graph.append(sum(1<<j for j,(Z,_)in enumerate(data)
                         if i!=j and isap(set(Y)&set(Z))))
    @cache
    def solve(mask):
        if mask==0:return 0
        p=mask&-mask
        j=p.bit_length()-1
        return max(data[j][1]+solve(mask&graph[j]),solve(mask-p))
    @cache
    def allowed(l,r):
        return solve(sum(1<<j for j,(Y,w)in enumerate(data)if -l<=Y[0] and Y[-1]<=r))
    return allowed

@cache
def fees(n,h,q,t):
    assert 6<=h<=10 and q==comb(h-1,2) and t==q-6
    W=quanta(h,q,t)
    table=TABLES[h,q,q]if h<=9 else labels10()
    non=price(n,table)
    return tuple(3*non+sum(W(c//g,(n-1-c)//g)for g in range(1,n))
                 for c in range((n+1)//2))

@cache
def phi(d):
    return sum(gcd(x,d)==1 for x in range(1,d))
def pairs(l,r,c):
    if not l<=c<=r or r-l<=2:return 0
    if c in (l,r):return phi(r-l)
    return int(gcd(c-l,r-c)==1)
@cache
def column(b,h,q,t,c,rate):
    unit=rate.denominator
    return tuple(tuple((3*unit*q*int(r-l+1>=5 and (r-l+1>=h or l<=c<=r)),
                       3*rate.numerator*hull(r-l+1)+unit*t*pairs(l,r,c))
                    for r in range(l+1,b)) for l in range(b))
@lru_cache(500000)
def board(b,h,q,t,c,rate,P,Q):
    if b<5 or not 0<=P<=Q<b:return 0
    if c>b-1-c and c!=-1:return board(b,h,q,t,b-1-c,rate,b-1-Q,b-1-P)
    unit=rate.denominator
    assert unit<10**40 and b<=119
    dp=[0]*b
    for l,terms in reversed(tuple(enumerate(column(b,h,q,t,c,rate)))):
        prior=dp;dp=[-10**70]*b
        top=0 if l==b-1 else -10**70
        for j in range(b-1,l,-1):
            if prior[j]>top:top=prior[j]
            dp[j]=top
        dp[l]=top
        base=0
        if l<=P:
            for r,(v,w) in enumerate(terms,l+1):
                base-=w
                if r>=Q:base+=v
                dp[r]+=base
        else:
            for r,(v,w) in enumerate(terms,l+1):
                base-=w
                dp[r]+=base
    return max(dp)//unit
@cache
def absent(n,d,h,q,p):
    rate=Fraction(int(d in PRIMES))
    return max(board(1+(n-1-j)//d,h,q,0,-1,rate,(p-j)//d,(p-j+d-1)//d)for j in range(d))
def bill(n,h,q,t,c,p):
    T=board(n,h,q,t,c,1-alpha(n),p,p)
    for d in range(2,(n-1)//4+1):
        rate=Fraction(int(d in PRIMES))
        j=c%d
        v=board(1+(n-1-j)//d,h,q,t,c//d,rate,(p-j)//d,(p-j+d-1)//d)
        T+=max(v,absent(n,d,h,q,p))
    return T

def reserve(n,q,t):
    delta=3*(q-1)-t
    assert delta>0 and 2*delta>=3*q
    return (n-5)*delta+21*q+4*(3+t)-2*(6+t)
def prove(n,h):
    q=comb(h-1,2);t=q-6
    costs=fees(n,h,q,t)
    base=3*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n))
    m,a,b=min((base-v-t*(comb(n-1,2)-c//2-(n-1-c)//2-c)-bill(n,h,q,t,c,p),c,p)
               for c,v in enumerate(costs)for p in range(n))
    return m-reserve(n,q,t),m,a,b

# For each h, the last n allowing small rows and the last n with all sizes >=5.
BANDS={6:(24,26),7:(31,34),8:(39,42),9:(48,52),10:(58,59)}
if __name__=='__main__':
    assert __debug__ and len(sys.argv)==1
    start=monotonic()
    print('ten',labels10(),flush=True)
    done=0
    for h,(last,clean)in BANDS.items():
        first=18 if h==6 else BANDS[h-1][0]+1
        for n in range(first,clean+1):
            a,b,c,p=prove(n,h)
            mode='ALL'if n<=last else'MIN5'
            ok=a>0 if n<=last else b>0
            print('PASS'if ok else'FAIL',n,h,mode,a,b,c,p,round(monotonic()-start,2),flush=True)
            assert ok
            done+=1
            column.cache_clear()
    print('CHECKED',done,round(monotonic()-start,2),flush=True)
