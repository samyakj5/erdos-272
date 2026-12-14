"""Independent forward recurrence at 37's center and at tight endpoint cells.

Uses the Portico primitive exception bounds and rooted list generator.
Reprices rooted exceptions from direct least-AP membership and checks
CRT by exhaustive enumeration of a common residue modulo the lcm.
"""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import gcd,lcm,comb
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
sys.path.insert(0, str(here))
from endpoints import EXACT
from axis6 import shapes
from figaudit import charges

def uncovered(Y):
    Y=set(Y)
    for x,y,z in combinations(sorted(Y),3):
        if set(range(x,z+1,gcd(y-x,z-x)))-Y:
            yield x,y,z

def regular(V):
    A=sorted(V)
    return len(A)>0 and len({v-u for u,v in zip(A,A[1:])})<=1

@cache
def roots(h):
    q=comb(h-1,2)
    shapes0 = set().union(*(shapes(k,3) for k in range(6,h)))
    shapes0 |= {tuple(x-c for x in Y) for Y in charges(6) for c in Y}
    costs={}
    for X in shapes0:
        T=list(uncovered(X))
        fee=4*(q-len(T))-(q-10)*sum(0 in L for L in T)
        if fee>0: costs[X]=fee
    adj={X:{Y for Y in costs if X!=Y and regular(set(X)&set(Y))} for X in costs}
    @cache
    def maximum(V):
        if not V:return 0
        Y=min(V,key=lambda X:len(adj[X]))
        return max(maximum(V-{Y}),costs[Y]+maximum(V&adj[Y]))
    def fees(n,c):
        return sum(maximum(frozenset(X for X in costs if 0<=c+X[0]*g and c+X[-1]*g<n)) for g in range(1,n))
    return fees

def count(d):
    return max(0,d-1-int(d%2==0))
def full(m):
    return sum((m-d)*count(d) for d in range(1,m))

@cache
def primes(n):
    return [p for p in range(2,n)if all(p%d for d in range(2,p))]
@cache
def share(n,p):
    return max((Fraction(count(d),sum(count(p*d-i-j)for i in range(p)for j in range(p))) for d in range(3,(n-1)//p+1)),default=Fraction(0))

def check(n,h,c,p,weak,final):
    q=comb(h-1,2)
    t=q-10
    cut=(n-1)//5
    @cache
    def grid(d,j,ignore=False,crt=None):
        A=list(range(j,n,d))
        if len(A)<6 or not A[0]<=p<=A[-1]:return 0
        center=A.index(c) if c in A and not ignore else None
        coef=(Fraction(int(d in primes(n))) if d>1 else
              1-sum(share(n,u) for u in primes(n) if crt is None or u>=5))
        unit=coef.denominator
        # Enumerate primitive slots directly.
        slots={}
        if center is not None:
            for x,y in combinations([i for i in range(len(A))if i!=center],2):
                lo,m,hi=sorted([x,y,center])
                if 2*m!=lo+hi and gcd(x-center,y-center)==1:
                    slots[lo,hi]=slots.get((lo,hi),0)+1
        # Traverse rows in increasing order, allowing the previous end at or before r.
        prev=[0]*len(A)
        for l in range(len(A)):
            prefix=max(prev[:l+1])
            new=[0]*len(A)
            new[l]=prefix
            total=0
            for r in range(l+1,len(A)):
                total-=4*coef.numerator*count(r-l)
                total-=unit*t*slots.get((l,r),0)
                if crt is not None:
                    total+=4*unit*sum(count((r-l)//m)*sign for m,sign in ((2,1),(3,1),(6,-1))
                                      if l%m==r%m==crt%m)
                if A[l]<=p<=A[r] and r-l>=5 and (r-l+1>=h or (center is not None and l<=center<=r)):
                    total+=4*unit*q
                prefix=max(prefix,prev[r])
                new[r]=prefix+total
            prev=new
        return max(prev)//unit
    # A nonnegative state exists by using only the empty choice.
    S=grid(1,0)
    by_step={}
    for d in range(2,cut+1):
        by_step[d]=[grid(d,j) for j in range(d)]
        S+=max(*by_step[d],grid(d,c%d,True))
    D=sum(2*b!=a+z for a,b,z in (sorted((x,y,c)) for x,y in combinations([i for i in range(n)if i!=c],2)))
    E=sum(EXACT[h][min(1+(n-1)//g,len(EXACT[h])-1)]for g in range(1,n))
    O=sum(full(1+(n-1)//(u*v))for u,v in combinations(primes(n),2))
    B=comb(n,2)+(n+3)//4
    value=4*(q*(B+1)-full(n)-E-O)-t*D-roots(h)(n,c)-((3*q+6)*(n+7)+20*(q-6))
    assert value-S==weak,(n,h,c,p,value-S,weak)
    if weak<=0:
        T=max(grid(1,0,False,i%6)+sum(V[i%d]for d,V in by_step.items())for i in range(lcm(*by_step)))
        assert value-min(S,T)==final,(n,h,c,p,value-min(S,T),final)
    else:
        assert weak==final
    print(n,h,c,p,weak,final)

if __name__=='__main__':
    assert __debug__
    for n in (37,48,59):
        selected=0
        for line in (here/('pairs%d.tsv'%n)).read_text().splitlines():
            N,h,c,p,w,s=map(int,line.split())
            assert n==N
            if (n==37 and p==18) or s<40:
                check(n,h,c,p,w,s)
                selected+=1
        print('PASS',n,selected)
