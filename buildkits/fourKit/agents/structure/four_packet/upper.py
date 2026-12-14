"""Two prices for rooted private triples. See Proposition four:upper in four.tex."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from itertools import combinations
from fractions import Fraction
from math import gcd,lcm,comb
from functools import cache,lru_cache
from quarks import allowance,private,price,isap,MAX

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

def missing(X):
    for a,b in combinations(X-{0},2):
        d=gcd(a,b)
        if any(i not in X for i in range(min(a,b,0),max(a,b,0)+1,d)):
            yield a,b

@cache
def shapes(m,b):
    # Normalize a nearest nonzero point to +1. See sec:four.
    assert m>=b+3
    rows=set(); D=lcm(*range(1,m))
    for f in range(1,b+1):
        for r in range(1,m-f):
            a=m-f-r-1
            if a>0 and 2*f>b:continue
            run=set(range(-a*D,(r+1)*D,D))
            candidates=set()
            for x in run-{0,D,-D}:
                for i in range(1,abs(x)//D+1):
                    for j in range(-(m-1-i),m):
                        y=x*j//i
                        if y not in run and abs(y)>=D and y not in (-(a+1)*D,(r+1)*D):
                            candidates.add(y)
            for add in combinations(candidates,f):
                X=run|set(add)
                g=gcd(*X)
                Y={x//g for x in X}
                if sum(1 for _ in missing(Y))>b:continue
                assert not isap(Y)
                for sign in (1,-1):rows.add(tuple(sorted(sign*x for x in Y)))
    return rows

def normroot(X,c):
    g=gcd(*(x-c for x in X))
    return tuple((x-c)//g for x in X)
@cache
def quanta(h,q,t):
    assert 7<=h<=13 and q==comb(h-1,2) and 2*(q-3)<=t<=3*(q-3)
    D=set()
    for m in range(4,h):D.update(shapes(m,min(2,m-3)))
    # Crooked quadruples with at least two AP triples. Normalize one to 0,2,4.
    for y in (-4,-2,1,3,6,8):
        X=tuple(sorted((0,2,4,y)))
        if not isap(X):
            for c in X:D.add(normroot(X,c))
    data=[]
    for Y in D:
        delta=6*(q-private(Y))-t*sum(1 for _ in missing(set(Y)))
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
    assert 7<=h<=13 and q==comb(h-1,2) and 2*(q-3)<=t<=3*(q-3)
    W=quanta(h,q,t)
    assert n<=MAX[h]
    table=allowance(h)
    non=price(n,table)
    return tuple(6*non+sum(W(c//g,(n-1-c)//g)for g in range(1,n))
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
    return tuple(tuple((6*unit*q*int(r-l+1>=4 and (r-l+1>=h or l<=c<=r)),
                       6*rate.numerator*hull(r-l+1)+unit*t*pairs(l,r,c))
                    for r in range(l+1,b)) for l in range(b))
@lru_cache(500000)
def board(b,h,q,t,c,rate,P,Q):
    if b<4 or not 0<=P<=Q<b:return 0
    if c>b-1-c and c!=-1:return board(b,h,q,t,b-1-c,rate,b-1-Q,b-1-P)
    unit=rate.denominator
    assert unit<10**40 and b<=69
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
    for d in range(2,(n-1)//3+1):
        rate=Fraction(int(d in PRIMES))
        j=c%d
        v=board(1+(n-1-j)//d,h,q,t,c//d,rate,(p-j)//d,(p-j+d-1)//d)
        T+=max(v,absent(n,d,h,q,p))
    return T

# Private triples outside c with an AP triple through c. Each gives a possible
# deficit-2 slot quadruple, unless that triple is already covered.
@cache
def graph(n,c):
    triples={}
    for x in range(n):
        if x==c:continue
        for y in (c+c-x,x+x-c,(c+x)//2 if (c+x)%2==0 else -1):
            if y<=x or y>=n:continue
            for z in range(n):
                if z in (c,x,y) or isap({c,x,z}) or isap({c,y,z}) or isap({x,y,z}):continue
                a,b=sorted((x,z));u,v=sorted((y,z))
                l=min(x,y,z);r=max(x,y,z)
                assert r-l>=3
                triples[a,b,u,v]=l,r
    return list(triples.items())
@cache
def extra(n,c,p,mode):
    crops={}
    for (a,b,u,v),(l,r) in graph(n,c):
        if min(c,l)>p or max(c,r)<p:continue
        assert mode==1
        for key in ((a,b),(u,v)):
            lo,hi=crops.get(key,(n,-1))
            crops[key]=min(l,lo),max(r,hi)
    D=[[0]*n for _ in range(n)]
    for l,r in crops.values():D[l][r]+=1
    return len(crops),D
def tilt(n,c,p,h,q,t,mode):
    if mode==0:return 0
    V,D=extra(n,c,p,mode)
    u=3*(q-3)-t
    r=1-alpha(n)
    den=r.denominator
    dp=[0]*n
    for l,terms in reversed(tuple(enumerate(column(n,h,q,t,c,r)))):
        for j in range(n-2,l,-1):
            if dp[j]<dp[j+1]:dp[j]=dp[j+1]
        dp[l]=dp[l+1] if l+1<n else 0
        base=0
        for j,(tx,ty) in enumerate(terms,l+1):
           base-=ty+den*u*D[l][j]
           if l<=p<=j:base+=tx
           dp[j]+=base
    return u*V+max(dp)//den-board(n,h,q,t,c,r,p,p)
def all4(n,h):
    q=comb(h-1,2)
    assert 22<=n<=69 and 7<=h<=13
    ts=[3*(q-3),2*(q-3)]
    fees0=[fees(n,h,q,t)for t in ts]
    base=6*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n))
    worst=10**9; count=0
    for c in range((n+1)//2):
      for p in range(n):
        best=-(10**10)
        for mode,t in enumerate(ts):
            reserve=6*q*4+(n-5)*(6*(q-1)-t)
            m=base-fees0[mode][c]-t*(comb(n-1,2)-c//2-(n-1-c)//2-c)
            m-=bill(n,h,q,t,c,p)+tilt(n,c,p,h,q,t,mode)+reserve
            best=max(best,m)
            if best>0:break
            count+=1
        worst=min(worst,best)
        if worst<=0:return worst,count,c,p
    return worst,count,-1,-1
BRACKETS=((22,23,7),(24,27,8),(28,33,9),(34,40,10),(41,51,11),
          (52,60,12),(61,69,13))
if __name__=='__main__':
    if not __debug__: raise RuntimeError("assertions required")
    board_set=set(map(int,sys.argv[1:])) or set(range(22,70))
    assert board_set<=set(range(22,70))
    for a,b,h in BRACKETS:
        for n in range(a,b+1):
            if n not in board_set:continue
            r,ct,c,p=all4(n,h)
            assert r>0 and c==p==-1,(n,h,r,c,p)
            print("CLOSED",n,h,r,ct,c,p,flush=True)
            column.cache_clear()
            board.cache_clear()
