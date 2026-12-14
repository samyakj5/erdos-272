"""Integer/rational checks for blocked-reserve.md. Python 3.9+, no dependencies."""
from fractions import Fraction as Q
from functools import cache
from itertools import combinations, product
from math import prod

primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)

def choose2(k):
    return k*(k-1)//2

def regular_cap(k):
    return max(0, (k+1)**2//4 - 3)

@cache
def full_cap(n):
    return sum(regular_cap(1+(n-1)//d) for d in range(1, (n+1)//2))

def target(n):
    return choose2(n)+(n+3)//4

def cutoff(n):
    # All avoiding members are regular APs.
    N = n-1
    for b in range(3, n):
        if choose2(N)-choose2(N-b)+b+full_cap(n)>target(n):
            return N//(b-1)
    return 1

@cache
def families(k):
    def powers(p):
        x=p
        while x<=k:
            yield x
            x*=p
    return [tuple(sorted(v for v in row if v))
            for row in product(*[(0,*powers(p)) for p in primes if p<=k])
            if any(row)]

@cache
def data(M,t):
    ds = [d for d in range(2,t+1) if any(d%q==0 for q in M)]
    odd = [prod(c) for i in range(1,len(M)+1,2) for c in combinations(M,i)]
    even = [prod(c) for i in range(2,len(M)+1,2) for c in combinations(M,i)]
    return ds,odd,even

def budget(n,M,t,L=None):
    N=n-1
    ds,odd,even=data(M,t)
    if L is None:
        # Simultaneous lower bound for D, upper bound for H and credit usage.
        lower=lambda k:max(0,n//k-1)
        upper=lambda k:N//k
        credit=N//4
    else:
        lower=upper=lambda k:L//k+(N-L)//k
        credit=sum(1 for d in range(1,L//2+1) if all(d%q for q in M))
    D=sum(choose2(lower(k)) for k in odd)-sum(choose2(upper(k)) for k in even)
    H=sum(upper(v*z)*upper(w*z) for v,w,z in combinations(M,3))
    G=sum(regular_cap(1+N//d) for d in ds)
    s=1+N//max(M)
    return D-H-G+n-s+N//4-credit

def tail(M,t):
    ds,_,_=data(M,t)
    A=(sum(Q(1,2*q*q) for q in M)
       -sum(Q(1,2*(v*w)**2) for v,w in combinations(M,2))
       -sum(Q(1,4*d*d) for d in ds)
       -sum(Q(1,v*w*z*z) for v,w,z in combinations(M,3)))
    B=1-Q(1,max(M))-sum(Q(5,2*q) for q in M)-sum(Q(1,d) for d in ds)
    return A,B

def rect(n,c,x):
    return (min(c,x)+1)*(n-max(c,x)) - int(abs(x-c)==1)

@cache
def duplicate_bound(n,c,x):
    m=abs(c-x)
    # Sides to the left of the smaller fixed point and right of the larger one.
    return sum(max(0,sum(1 for h in range(1,m) for q in primes
                          if m%(h*q)==0 and m//h<=side)-1)
               for side in (min(c,x), n-1-max(c,x)))

def tiny_budget(n,c,x,y):
    both=(min(c,x,y)+1)*(n-max(c,x,y))
    paid=max(n-2,rect(n,c,x)+duplicate_bound(n,c,x))
    cost=full_cap(n)-regular_cap(n)+n+paid+rect(n,c,y)-both
    return target(n)-cost

def check():
    assert sum(Q(1,j*j) for j in range(1,7))+Q(1,6) < Q(5,3)
    assert sum(Q(1,j) for j in range(1,200)) < 6
    assert Q(5,12)+Q(1,400)+Q(1,17)+Q(8,399)+Q(1,399**2) < Q(1,2)
    for M in families(16):
        A,B=tail(M,16)
        assert A>0 and 399*A+B>=0
    print("Tail verified for every n >= 400.")
    total=0
    for n in range(5,400):
        t=cutoff(n)
        assert t<=21
        for M in families(t):
            total+=1
            if budget(n,M,t)<0:
                for L in range((n-1)//2+1):
                    assert budget(n,M,t,L)>=0, (n,M,L)
    print("Regular unaligned cases verified for 5 <= n < 400.",total,"blocker lists.")
    for n in range(3,400):
        if full_cap(n)+2*(n-1)<=target(n):
            continue
        assert n<=31
        for c in range((n+1)//2):
            for x in range(n):
                for y in range(n):
                    if c==x or c==y or x==y or not (c-x)%(y-x):
                        continue
                    if tiny_budget(n,c,x,y)<0:
                        assert tiny_budget(n,c,x,y)==-1 and n in (7,13)
            if n in (7,13):
                for T in combinations(range(n),3):
                    XY=[(x,y) for x in T for y in T if x!=c and y!=c and x!=y]
                    if any((c-x)%(y-x)==0 for x,y in XY):
                        continue
                    if all(tiny_budget(n,c,x,y)<0 for x,y in XY):
                        assert len(set(T)&{0,(n-1)//2,n-1})<2
    print("Tiny unaligned cases verified for 3 <= n < 400.")

if __name__=='__main__':
    check()
