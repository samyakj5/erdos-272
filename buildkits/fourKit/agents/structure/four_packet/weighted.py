"""Complement to upper.py with two first-hit allowances. See sec:four."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from upper import *
from odd_extra import primary
from quarks import pack,shapes as unrooted
import upper as f
@cache
def root(h,t,V,singleton):
    D=set()
    for m in range(5 if singleton else 4,h):D.update(shapes(m,min(2,m-3)))
    for y in (() if singleton else (-4,-2,1,3,6,8)):
        X=tuple(sorted((0,2,4,y)))
        if not isap(X):
            for i in X:D.add(normroot(X,i))
    if singleton:
        for Y in unrooted(69,5):
            for c in Y:D.add(normroot(Y,c))
    data=[]
    for Y in D:
        delta=V*((6 if singleton else 3)-private(Y))+t*((3 if singleton else 2)-sum(1 for _ in missing(set(Y))))
        if delta>0:data.append((Y,delta))
    data.sort(key=lambda r:(-r[1],r[0]))
    graph=[]
    for i,(Y,a)in enumerate(data):
        graph.append(sum(1<<j for j,(Z,_)in enumerate(data)
                         if i!=j and isap(set(Y)&set(Z))))
    @cache
    def solve(mask):
        if mask==0:return 0
        p=mask&-mask;j=p.bit_length()-1
        return max(data[j][1]+solve(mask&graph[j]),solve(mask-p))
    @cache
    def fee(l,r):
        return solve(sum(1<<i for i,(Y,v) in enumerate(data) if Y[0]>=-l and Y[-1]<=r))
    return fee
def w(c,n,h,q,t,V,singleton):
    fee=root(h,t,V,singleton)
    return sum(fee(c//g,(n-1-c)//g)for g in range(1,n))
@cache
def tab(h):
    return pack(unrooted(69,h))
def grid(n,c,p,H,q,D,V,d,j,a=None,b=None):
    N=(n-1-j)//d+1
    if not j<=p<=j+d*(N-1):return 0
    root=c//d if c%d==j else -1
    if N<4 or (root==-1 and N<H):return 0
    den,weights=primary(n,a,b)if d==1 else (1,None)
    dp=[0]*N
    den*=6
    for l in range(N-2,-1,-1):
        for r in range(N-2,l,-1):dp[r]=max(dp[r],dp[r+1])
        dp[l]=dp[l+1]
        val=0
        for r in range(l+1,N):
            if j+d*l<=p<=j+d*r and r-l>=3 and (r-l+1>=H or l<=root<=r):
                val+=6*q*den
            if root!=-1:val-=den*D*f.pairs(l,r,root)
            if d==1:val-=weights[l][r-l-1]*V
            elif d in f.PRIMES:val-=6*V*f.hull(r-l+1)
            dp[r]+=val
    return max(dp)//den
def lift(n,c,p,H,q,D,V):
    assert (n-1)//3<=22
    data={(d,j):grid(n,c,p,H,q,D,V,d,j) for d in range(2,(n-1)//3+1)for j in range(d)}
    def best(r):
        total=grid(n,c,p,H,q,D,V,1,0,r%2,r%3)
        def score(j,L):return sum(data.get((d,j%d),0)for d in L)
        total+=score(r,(2,3,6))
        for M,L in ((8,(4,8,12,16)),(3,(9,18)),(5,(5,10,15)),(7,(7,14,21)),(10,(20,)),(11,(11,22)),(13,(13,)),(17,(17,)),(19,(19,))):
            total+=max(score(r+6*i,L)for i in range(M))
        return total
    return max(best(r)for r in range(6))
def margin(n,c,p,h,v,t,singleton):
    q=comb(h-1,2);Q=6*q
    A=Q-(6*v+3*t if singleton else 3*v+2*t)
    assert 0<=v<=6 and A>=0 and t>=0 and 52<=n<=69 and h in (11,12) and h<n and 0<=2*c<n
    B=comb(n,2)+(n+3)//4
    save=h-6 if n<=60 else 0
    er=w(c,n,h,q,t,v,singleton)+v*price(n,tab(h))
    if singleton:
        reserve=(Q-A)*((n-1)//3)+(6-v)*q*9*(n-h-1)-A*save
    else:
        x=4*Q+(n-5)*(2*v+t)+(6-v)*q*4*(n-h)
        y=Q+(6-v)*q*(7*(n-h)-4)-A*max(0,save-1)
        reserve=max(x,y)
    raw=t*(comb(n-1,2)-c//2-(n-1-c)//2-c)
    base=v*(net(n)+overlaps(n))
    reg=lift(n,c,p,h,q,t,v)
    u=A*(h*(n-2)-comb(h,2))
    return Q*(B+1)-(base+raw+reg+er+u+reserve)
def trials(n,c,p,h,singleton):
    q=comb(h-1,2)
    distance=abs(c-p)
    if singleton:
        yield 6,2*(q-6)
        yield 4,2*(q-4)
    first=3 if distance<=n//8 else 6
    for v in dict.fromkeys((first,3,6,4,5,2)):
        u=(2*q-2*v if singleton else 3*q-(3*v+1)//2)
        k=max(0,u-u*distance//(n//2 if singleton else n//3))
        if v==6 and 3*distance>=n-3:k=0
        for t in dict.fromkeys((k,u,u*7//8,u*3//4,u//2,u//4,0)):
            yield v,t
    yield 6,2

def run(n,h,which):
    tests=0;bad=0;small=10**12
    for c in range((n+1)//2):
        for p in range(n):
            best=-10**12
            for v,t in trials(n,c,p,h,which):
                d=margin(n,c,p,h,v,t,which);tests+=1
                best=max(best,d)
                if d>0:break
            if best<=0:
                bad+=1
                if bad<=10:print('MISS',n,h,int(which),c,p,best,flush=True)
            small=min(small,best)
    print('RESULT',n,h,int(which),small,bad,tests,flush=True)
    primary.cache_clear()
    return small>0

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    for a in sys.argv[1:]:
        l,r,h,j=map(int,a.split(':'))
        assert 52<=l<=r<=69 and h in (11,12) and j in (0,1,2)
        for n in range(r,l-1,-1):
            for which in (0,1):
                if j==which or j==2:run(n,h,bool(which))
