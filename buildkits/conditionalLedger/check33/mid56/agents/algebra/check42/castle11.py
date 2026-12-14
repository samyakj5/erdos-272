"""Fixed threshold h=11. All regular grids with rooted and global triple charges."""
from pathlib import Path
from itertools import combinations
from fractions import Fraction
import sys
from math import gcd,comb
from functools import cache,lru_cache
from time import monotonic
sys.path.insert(0,str(Path(__file__).resolve().parent))
from axis6 import missing,shapes,isap
PRIMES=(2,3,5,7,11,13,17,19,23,29,31)
def norm(X):
    D=sorted(Fraction(x)for x in X)
    from math import lcm
    m=lcm(*(x.denominator for x in D))
    A=tuple(int((x-D[0])*m)for x in D);g=gcd(*A)
    return tuple(x//g for x in A)
def private(X):
    V=set(X)
    return sum(any(i not in V for i in range(x,z,gcd(y-x,z-y))) for x,y,z in combinations(X,3))
@cache
def single(m):
    p=tuple(range(1,m+1));rows=set()
    for y in tuple(-a for a in range(1,m))+tuple(Fraction(2*a+1,2)for a in range(1,m)):
        S=norm(p+(y,))
        for Y in S,tuple(S[-1]-x for x in reversed(S)):rows.add(Y)
    return rows
@cache
def quanta(q,t):
    D=set()
    for m in range(5,11):D.update(shapes(m,2))
    for Y in single(4):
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
def nloss(q):
    pool=[]
    for m in range(10,14):
        for Y in single(m):
            f=q-private(Y)
            if f>0:pool.append((f,Y))
    pool.sort(reverse=True)
    H=max(Y[-1]for _,Y in pool)
    table=[0]
    for width in range(1,2*H+2):
        colors=[];loss=0
        for w,Y in pool:
            for i in range(min(H+1,width-Y[-1])):
                X=frozenset(i+y for y in Y)
                for group in colors:
                    if all(not (U:=X&Z) or not isap(U) for Z in group):
                        group.append(X);break
                else:
                    colors.append([X]);loss+=w
        table.append(loss)
    return tuple(table)
@cache
def nonroot(n,q):
    v=nloss(q)
    return sum(v[min(len(v)-1,1+(n-1)//d)] for d in range(1,n))
@cache
def fees(n,h,q,t):
    assert h==11 and q==45 and t==q-6
    W=quanta(q,t)
    non=nonroot(n,q)
    return tuple(3*non+sum(W(c//g,(n-1-c)//g)for g in range(1,n))
                 for c in range((n+1)//2))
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

def audit(N=90):
    for k in range(11,16):
        for m in range(2,k):
            f=k-m
            den=sum((k-j)*phi(j)for j in range(m,k))
            if k==12 and m==8:den+=2*phi(7)
            if den>=45 or (f==1 and m<=13):continue
            def tally(d,y):
                P=set(range(0,d*m,d));fee=0
                for x,z in combinations(P,2):
                    g=gcd(x-y,z-y)
                    l=min(y,x,z);r=max(y,x,z)
                    if r-l>=m*g:fee+=1;continue
                    V=set(range(l,r+1,g))
                    if -d in V or m*d in V or len(V-P)>f:fee+=1
                return fee
            mini=min(tally(d,y)
                     for d in range(1,(N-1)//(m-1)+1)
                     for y in range((m-1)*d+1-N,N)
                     if y not in range(-d,(m+1)*d,d))
            print('tail',k,m,den,mini,f*mini,flush=True)
            if f*mini<45:
                assert k==11 and m in (8,9)
                for d in range(1,(N-1)//(m-1)+1):
                    A=range((m-1)*d+1-N,N)
                    B=range(-d,(m+1)*d,d)
                    C=[(y,tally(d,y)) for y in A if y not in B]
                    P=set(range(0,d*m,d))
                    for Y in combinations([(y,g) for y,g in C if g+mini*(f-1)<45],f):
                        if sum(g for _,g in Y)>=45:continue
                        V=P.union(y for y,_ in Y)
                        longest=any(all(a+i*b in V for i in range(1,m+1))
                             for a in V for b in range(1,(max(V)-a)//m+1))
                        assert longest or private(sorted(V))>=45,(k,m,d,Y,private(sorted(V)))
    assert all(m<5 or m>11 or len(shapes(m,2))>=0 for m in range(5,11))
if __name__=='__main__':
    assert __debug__ and len(sys.argv) in (1,3)
    start=monotonic()
    a,b=map(int,sys.argv[1:])if len(sys.argv)==3 else (22,76)
    assert 18<=a<=b<=90
    audit()
    print('unrooted',nloss(45),flush=True)
    total=failed=0
    for n in range(a,b+1):
        w,u,c,p=prove(n,11)
        total+=1;failed+=int(w<=0)
        print('PASS'if w>0 else 'OPEN',n,w,u,c,p,round(monotonic()-start,3),flush=True)
        column.cache_clear()
    print('CHECKED',total,failed,round(monotonic()-start,3),flush=True)
    if failed:raise SystemExit(2)
