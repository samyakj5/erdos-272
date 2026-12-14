from itertools import combinations,product
from fractions import Fraction
from math import prod
from functools import cache
PRIMES=[2,3,5,7,11,13,17,19,23,29,31]
def f(k):
 return max(0,(k+1)**2//4-3)
def pair(k):
 return k*(k-1)//2 if k>1 else 0
def a(n):
 return sum(f(1+(n-1)//d) for d in range(1,(n+1)//2))
def cutoff(n):
 total=a(n)
 ans=pair(n)+(n+3)//4
 b=next((j for j in range(3,n) if pair(n-1)-pair(n-1-j)+j+total>ans),n)
 return (n-1)//(b-1)
@cache
def families(k):
 def powers(p):
  x=p
  while x<=k:yield x;x*=p
 return [tuple(sorted(v for v in row if v)) for row in product(*[[0,*list(powers(p))] for p in PRIMES if p<=k]) if any(row)]
@cache
def data(M,t):
 q=max(M)
 ds=[d for d in range(2,t+1) if any(d%e==0 for e in M)]
 P=[v*w for v,w in combinations(M,2)]
 R=[q*v*w for v,w in combinations(M[:-1],2)]
 odd=[prod(c) for i in range(1,len(M)+1,2) for c in combinations(M,i)]
 even=[prod(c) for i in range(2,len(M)+1,2) for c in combinations(M,i)]
 return q,ds,P,R,odd,even
def score(n,M,t):
 N=n-1
 q,ds,P,R,odd,even=data(M,t)
 D=sum(pair(N//k-(N%k!=k-1)) for k in odd)-sum(pair(N//k) for k in even)
 G=sum(f(1+N//d) for d in ds)
 V=sum(N//p for p in P)
 W=sum(1+N//p for p in R)
 H=sum((N//(v*z))*(N//(w*z)) for v,w,z in combinations(M,3))
 S=1+N//q
 return D-G-H+N+1-S,(D-G-H,D,G,H,V,W,S)
if __name__=='__main__':
 for n in range(15,401):
  t=cutoff(n)
  z=min((score(n,m,t),m) for m in families(t))
  if z[0][0]<0 or n%25==0:print(n,t,z)

def score_exact(n,M,t):
 N=n-1
 q,ds,P,R,odd,even=data(M,t)
 G=sum(f(1+N//d) for d in ds)
 S=1+N//q
 def exact(L):
  cnt=lambda k:L//k+(N-L)//k
  D=sum(pair(cnt(k)) for k in odd)-sum(pair(cnt(k)) for k in even)
  H=sum(cnt(v*z)*cnt(w*z) for v,w,z in combinations(M,3))
  credit=N//4-sum(1 for d in range(1,L//2+1) if all(d%v for v in M))
  return D-G-H+N+1-S+credit,(D-G-H,D,G,H,credit,S,L)
 return min(exact(L) for L in range(N//2+1))

def tail(M,t):
 q,ds,P,R,odd,even=data(M,t)
 A=(sum(Fraction(1,2*k*k) for k in M)-sum(Fraction(1,2*k*k) for k in P)-sum(Fraction(1,4*d*d) for d in ds)
    -sum(Fraction(1,v*w*z*z) for v,w,z in combinations(M,3)))
 B=1-Fraction(1,q)-sum(Fraction(5,2*k) for k in M)-sum(Fraction(1,d) for d in ds)
 return A,B
