"""CRT and conditioned prices for the last (c,p) in odd.py."""
from functools import cache,lru_cache
from math import gcd,comb
from fractions import Fraction
from itertools import combinations
import upper as f,quarks as k
from upper import shapes,isap,missing,private
@cache
def normalized(H):
    F=k.shapes(59,H)
    M=max(X[-1] for X in F)
    rows=sorted(((v, k.mask(x+M-b for x in X), b, X[-1]-b)
                  for X,v in F.items() for b in range(X[-1]+1)),reverse=True)
    graph=[sum(1<<j for j,(_,m,_,_)in enumerate(rows) if i!=j and k.compatible(mask&m))
                for i,(_,mask,_,_)in enumerate(rows)]
    @cache
    def fit(l,r,ceil,root):
        return sum(1<<i for i,(_,mask,a,b) in enumerate(rows) if a<=l and ceil<=b<=r
                    and not (root>=0 and mask>>root&1))
    @lru_cache(65000)
    def coloring(mask):
        t=0
        while mask:
            i=(mask&-mask).bit_length()-1;t+=rows[i][0]
            available=mask
            while available:
                v=available&-available
                j=v.bit_length()-1
                mask^=v
                available&=~(v|graph[j])
        return t
    @lru_cache(65000)
    def solve(mask):
        t=0
        while mask and coloring(mask)>t:
            v=mask&-mask;i=v.bit_length()-1;mask-=v
            t=max(t,rows[i][0]+solve(mask&graph[i]))
        return t
    def fixed(l,r,ceil,root):
        m=root+M if root is not None and -M<=root<=M else -1
        return solve(fit(min(M,l),min(M,r),ceil,m))
    return fixed

def longfee(n,c,p,H):
    take=normalized(H)
    v=0
    for g in range(1,(n-1)//(H-1)+1):
        best=0
        for j in range(g):
            l=(p-j)//g
            r=(n-1-j)//g-l
            best=max(best,take(l,r,int((p-j)%g!=0),c//g-l if c%g==j else None))
        v+=best
    return 6*v

@cache
def corners(H):
    D=set(shapes(5,2))
    for m in range(6,H):D.update(shapes(m,3))
    for h in range(5,min(H,7)+1):
        for Y in k.shapes(59,h):
            for x in Y:D.add(tuple(z-x for z in Y))
    for Y in combinations((-8,-4,-2,-1,1,2,4,8),4):
        if gcd(*Y)>1:continue
        X=tuple(sorted((0,*Y)))
        if not isap(X):D.add(X)
    cells=sorted((X,private(X),tuple(missing(set(X))))for X in D)
    A=[sum(1<<j for j,(Y,_,_) in enumerate(cells) if i!=j and isap(set(X)&set(Y)))
            for i,(X,_,_)in enumerate(cells)]
    return cells,A
@cache
def placement(n,c,H):
    bank=[]
    for g in range(1,n):
        row=tuple((c+g*Y[0],c+g*Y[-1],i,v,tuple((c+g*x,c+g*y)for x,y in P))
                  for i,(Y,v,P)in enumerate(corners(H)[0]) if 0<=c+g*Y[0] and c+g*Y[-1]<n)
        if row:bank.append(row)
    return bank
def shortfee(n,c,p,H,q,W):
    graph=corners(H)[1];cost=0
    for row in placement(n,c,H):
        w={}
        for a,b,i,v,P in row:
            if a<=p<=b:
                d=6*(q-v)-sum(W[x,y] for x,y in P)
                if d>0:w[i]=d
        @cache
        def solve(m):
            if not m:return 0
            v=m&-m;i=v.bit_length()-1
            return max(solve(m-v),w[i]+solve(m&graph[i]))
        cost+=solve(sum(1<<j for j in w));solve.cache_clear()
    return cost
def slots(n,c,p,t,s):
    A=[]
    for i in range(4):
        for d in range(1,n):
            P=tuple(c+(j-i)*d for j in range(4))
            if P[0]<0 or P[-1]>=n:continue
            A.append(P)
    U={x for P in A for x in P};V={x for P in A if P[0]<=p<=P[-1] for x in P}
    Z=set(range(p,n)if c<=p else range(p+1))
    W={}
    R=0
    D=[{} for _ in range(n)]
    for x,y in combinations(range(n),2):
        if x==c or y==c:continue
        d=gcd(x-c,y-c)
        l=min(c,x)//d;r=max(c,y)//d
        if r-l<3:continue
        w=t if x in V or y in V or (x in U and y in Z) or (x in Z and y in U) else s
        R+=w;W[x,y]=W[y,x]=w
        D[d][l,r]=D[d].get((l,r),0)+w
    return W,R,D
@cache
def primary(n,a,b):
    coef=1-f.alpha(n)
    for d in (2,3):
        coef+=max((Fraction(f.hull(j+1),d**3*(j-1)-
            sum((d*j-s-u)%2==0 for s in range(d) for u in range(d))) for j in range(3,f.width(n,d))),default=0)
    den=coef.denominator
    rows=[]
    for l in range(n):
        row=[]
        for r in range(l+1,n):
            z=0
            if l%2==r%2==a:z+=f.hull((r-l)//2+1)
            if l%3==r%3==b:z+=f.hull((r-l)//3+1)
            if l%2==r%2==a and l%3==r%3==b:z-=f.hull((r-l)//6+1)
            row.append(6*(coef.numerator*f.hull(r-l+1)-z*den))
        rows.append(row)
    return den,rows

def grid(n,c,p,H,q,D,d,j,a=None,b=None):
    N=(n-1-j)//d+1
    if not j<=p<=j+d*(N-1):return 0
    root=c//d if c%d==j else -1
    den,weights=primary(n,a,b)if d==1 else (1,None)
    dp=[0]*N
    for l in range(N-2,-1,-1):
        for r in range(N-2,l,-1):dp[r]=max(dp[r],dp[r+1])
        dp[l]=dp[l+1]
        val=0
        for r in range(l+1,N):
            if j+d*l<=p<=j+d*r and r-l>=4 and (r-l+1>=H or l<=root<=r):
                val+=6*q*den
            if root!=-1:val-=den*D[d].get((l,r),0)
            if d==1:val-=weights[l][r-l-1]
            elif d in f.PRIMES:val-=6*f.hull(r-l+1)
            dp[r]+=val
    return max(dp)//den
def lift(n,c,p,H,q,D):
    assert (n-1)//4<=14
    data={(d,j):grid(n,c,p,H,q,D,d,j) for d in range(2,(n-1)//4+1)for j in range(d)}
    def best(r):
        total=grid(n,c,p,H,q,D,1,0,r%2,r%3)
        def score(j,L):return sum(data.get((d,j%d),0)for d in L)
        total+=score(r,(2,3,6))
        for M,L in ((4,(4,8,12)),(3,(9,)),(5,(5,10)),(7,(7,14)),(11,(11,)),(13,(13,))):
            total+=max(score(r+6*i,L)for i in range(M))
        return total
    return max(best(r)for r in range(6))
def strong(n,c,p,H,q,usual):
    t=2*(q-6);s=2*(3*(q-6)//4)
    W,Z,D=slots(n,c,p,t,s)
    raw=6*(q*(comb(n,2)+(n+3)//4+1)-f.net(n)-f.overlaps(n))
    raw-=Z+lift(n,c,p,H,q,D)+shortfee(n,c,p,H,q,W)
    return raw-(longfee(n,c,p,H) if H<=7 else usual),s
