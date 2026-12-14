"""Charges for two arithmetic traces of total size at least five."""
from functools import lru_cache
from math import comb
from double77 import doubled
@lru_cache(30000)
def aligned(A,T,z,i):
    p=A-1;c=p-i;n=A+T-1
    out=0
    for d in range(-n//2,n//2+1):
        if not d:continue
        for q in (2,3):
            l,r=sorted((c+d,c-q*d))
            if 0<=l<p<r<n and (l+1)*(n-r)<=z:out+=1
    return out
@lru_cache(100000)
def bill(A,T,z,r,s,Q,e,p,q):
    U=(A-Q)*(T-Q) if Q else 0
    m=r+s
    if min(A-r,T-s)**2<=z:return 10**9
    ans=q*min(3*doubled(A,T,z),z+aligned(A,T,z,0))
    def limit(a,i):
        if i==0:return 0
        return min(z//(a-i),(z-U)//(Q-i)if Q else z)
    def strip(a,b,k,x,side):
        cost=0
        for i in range(1,k+1):
            u=min(x,limit(a,i))
            if 2*(b+i-u)<=max(a-1-i,b-1+i):return 10**9
            carry=m+1-i-(min(r,i)if side else min(s,i-1))
            def charge(t):
                slots=max(4,(a-1-i)//2)
                rich=min(t,4)
                one=t+4*(t-rich)+slots*rich
                return q*(z+aligned(a,b,z,i)+2*comb(t,2)+one-carry*t)-3*p*t
            cost+=max(charge(v)for v in range(u+1))
        return cost
    best=0
    for X in range(limit(A,r)+1):
        Y=min(limit(T,s),(z-X*(A-r))//(T-s-X))
        if Q:Y=min(Y,(z-U-X*(Q-r))//(Q-s))
        if Y<0:continue
        best=max(best,strip(A,T,r,X,False)+strip(T,A,s,Y,True))
    return (2*(ans+best))//3
def edge(*args):return bill(*args,0,1)//2
