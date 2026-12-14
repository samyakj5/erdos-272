from functools import cache
from math import gcd
@cache
def fee(g):
    return 2*max(0,sum(sum(1 for p in range(2,k+1) if k%p==0 and all(p%i for i in range(2,p))) for k in range(2,g+1) if g%k==0)-1)
@cache
def cost(w,A):
    if A<=0:return 0
    S=w+1
    best=10**6
    for l in range(1,S//2+1):
        r=S-l
        Z=l*r-A
        if Z<1+(l>1)+(r>1):continue
        def paid(L,i):
            if i==L:return 0
            return max(0,max(L,w-Z//(L-i))-2-fee(i))
        for i in range(1,l+1):
            if i>Z:break
            a=paid(l,i)
            if a>=best:continue
            for j in range(1,min(r,Z//i)+1):
                if i==l and j==r:continue
                b=paid(r,j)
                value=max(a,b,a+b-1)
                if i==l or j==r:
                    g=i if i<l else j
                    value=max(value,w-2-fee(g))
                best=min(best,value)
    return best
