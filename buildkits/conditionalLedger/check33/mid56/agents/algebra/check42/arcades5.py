"""Second branch for k=5 or direct count of few members below six."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from portico5 import *
@cache
def ncell(b,h,q,t,c,rate):
    unit=rate.denominator
    return tuple(tuple((4*unit*q*int(r-l+1>=6 and (r-l+1>=h or l<=c<=r)),
                       4*rate.numerator*hull(r-l+1)+unit*t*pairs(l,r,c))
                    for r in range(l+1,b)) for l in range(b-1))
@lru_cache(1000000)
def get(b,h,q,t,c,rate,P,Q):
    if b<6 or not 0<=P<=Q<b:return 0
    if c>b-1-c and c!=-1:return get(b,h,q,t,b-1-c,rate,b-1-Q,b-1-P)
    unit=rate.denominator
    assert unit<10**40 and b<=70
    dp=[0]*b
    for l,terms in reversed(tuple(enumerate(ncell(b,h,q,t,c,rate)))):
        for j in range(b-2,l,-1):
            if dp[j]<dp[j+1]:dp[j]=dp[j+1]
        dp[l]=dp[l+1]
        base=0
        for r,(v,w) in enumerate(terms,l+1):
            base-=w
            if l<=P and r>=Q:base+=v
            dp[r]+=base
    return max(dp)//unit
@cache
def absent6(n,d,h,q,p):
    rate=Fraction(int(d in PRIMES))
    return max(get(1+(n-1-j)//d,h,q,0,-1,rate,(p-j)//d,(p-j+d-1)//d)for j in range(d))
def bill6(n,h,q,t,c,p):
    T=get(n,h,q,t,c,1-alpha(n),p,p)
    for d in range(2,(n-1)//5+1):
        rate=Fraction(int(d in PRIMES))
        j=c%d
        v=get(1+(n-1-j)//d,h,q,t,c//d,rate,(p-j)//d,(p-j+d-1)//d)
        T+=max(v,absent6(n,d,h,q,p))
    return T
@cache
def rfee(h,q,t):
    D=set()
    for m in range(6,h):D.update(shapes(m,3))
    if h>6:
        for Y in six():
            for c in Y:D.add(tuple(x-c for x in Y))
    data=[]
    for Y in D:
        delta=4*(q-private(Y))-t*sum(1 for _ in missing(set(Y)))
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
def prove6(n,h):
    q=comb(h-1,2);t=q-10
    assert t>=0
    W=rfee(h,q,t)
    B=4*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n)-price(n,EXACT[h]))
    V=[]
    for c in range((n+1)//2):
        d=comb(n-1,2)-c//2-(n-1-c)//2-c
        val=B-t*d-sum(W(c//g,(n-1-c)//g)for g in range(1,n))
        V.append(min((val-bill6(n,h,q,t,c,p),c,p)for p in range(n)))
    m,c,p=min(V)
    return (m-1)//(4*q),m-4*q*n,c,p
if __name__=='__main__':
    t=monotonic()
    for h,span in [(6,[24,25,26,27,28]),(7,[33,37,39,41]),(8,[43,46,48,50,52]),(9,[54,55,56,57,58,59])]:
        for n in span:
            print('room',n,h,*prove6(n,h),round(monotonic()-t,2),flush=True)
            ncell.cache_clear()
