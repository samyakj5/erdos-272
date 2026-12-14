"""A joint reserve for all short regular and crooked members through a given pair."""
from functools import cache
from math import gcd
from itertools import combinations
def divisors(g,k):
    return [u for u in range(2,k-2)if not g%u]
def omega(u):
    n=0
    for p in range(2,u+1):
        if u%p:continue
        n+=1
        while u%p==0:u//=p
    return n
def extras(g,k):
    D=divisors(g,k)
    cost=sum(1 for a,b in combinations(D,2)if b%a and a+b-gcd(a,b)+1<k)
    return cost+2*sum(omega(u)for u in D)
def choices(n,k,x,g):
    for u in range(1,k-1):
        if g%u or u==g:continue
        d=g//u
        for t in range(max(u+1,3),k):
            for l in range(t-u):
                if x-l*d>=1 and x+(t-1-l)*d<=n:
                    yield tuple(x+j*d for j in range(-l,t-l)if j!=0 and j!=u)
def free(rows):
    A={}
    def augment(i,seen):
        for j in rows[i]:
            if j in seen:continue
            seen.add(j)
            if j not in A or augment(A[j],seen):
                A[j]=i;return True
        return False
    for i in range(len(rows)):augment(i,set())
    assert len(set(A.values()))==len(A) and all(j in rows[i] for j,i in A.items())
    return len(rows)-len(A)
@cache
def reserve(n,k):
    assert 4<=k<=10
    best=0
    for g in range(1,n):
        e=extras(g,k)
        for x in range(1,(n+1-g)//2+1):
            rows=list(choices(n,k,x,g))
            if len(rows)+e>best:best=max(best,free(rows)+e)
    return n-1+best
if __name__=='__main__':
 for n in (80,90,95,97,99,100,103,110,119):
    print(n,[reserve(n,k)-n+1 for k in range(4,11)])
