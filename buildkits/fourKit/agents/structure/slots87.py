"""Three units per row of size at least five, allowing only available exceptional pairs."""
from math import comb
from functools import lru_cache
@lru_cache(100000)
def counts(n,A,T,i,z,u):
    o=n+1-A-T;left=A-i;right=T+i
    def allowed(x,y):
        x,y=sorted((x,y))
        if x<=-left-o or y>=right+o:return False
        if x<=-left or y>=right:return True
        if x>0:return y>=right-u
        return y>i and (left+x)*(right-y)<=z
    val=0
    for d in range(-n//2,n//2+1):
        if d:
            for m in (-2,-3,4,6,6):
                val+=int(allowed(d,m*d))
    return val
@lru_cache(120000)
def bill(n,A,T,z,r,s,Q,p,q):
    o=n+1-A-T
    U=(A-Q)*(T-Q)if Q else 0
    if min(A-r,T-s)**2<=z:return 10**9
    def limit(a,i):return min(z//(a-i),(z-U)//(Q-i)if Q else z)if i else 0
    def slot(a,b,i,x,used):
        res=0
        for u in range(min(x,limit(a,i))+1):
            w=(o+u)*(n-2-used)-comb(o+u,2)+z-(a-i)*u
            res=max(res,(w+counts(n,a,b,i,z,u))*q-3*p*u)
        return res
    piv=slot(A,T,0,0,0)
    best=0
    for X in range(limit(A,r)+1):
        Y=min(limit(T,s),(z-X*(A-r))//(T-s-X))
        if Q:Y=min(Y,(z-U-X*(Q-r))//(Q-s))
        if Y<0:continue
        v=sum(slot(A,T,i,X,i+min(i-1,s))for i in range(1,r+1))
        v+=sum(slot(T,A,i,Y,i+min(i,r))for i in range(1,s+1))
        best=max(best,v)
    return 2*(piv+best)//3
