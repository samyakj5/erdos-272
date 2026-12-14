"""Positive terminal exceptions, including exterior positions."""
from functools import lru_cache
from math import comb
from cloud45 import few
from guard89 import save

@lru_cache(120000)
def bill(n,L,A,T,z,r,s,Q,e,p=0,q=1):
    o=n+1-A-T;m=r+s
    U=(A-Q)*(T-Q) if Q else 0
    a=min(A-r,T-s)
    if a*a<=z:return 10**9
    def limit(a,k):
        if not k:return 0
        return min(z//(a-k),(z-U)//(Q-k)if Q else z)
    tail=o*(n-2)-comb(o,2)
    pivot=q*(z+tail+few(n,L,A,T,0,z,0))
    best=0
    for X in range(limit(A,r)+1):
        Y=min(limit(T,s),(z-X*(A-r))//(T-s-X))
        if Q:Y=min(Y,(z-U-X*(Q-r))//(Q-s))
        for Y in range(Y+1):
            if Y<0:continue
            cap=max(m,3 if min(T-X,A-Y)**2>e+z else 4) if L==4 else 0
            dp=[0]+[-1000000]*cap
            carried=0
            for i in range(1,max(r,s)+1):
                for a,b,k,x,opp in ((A,T,r,X,min(s,i-1)),(T,A,s,Y,min(r,i))):
                    if i>k:continue
                    x=min(x,limit(a,i))
                    longest=max(a-1-i,b-1+i)+o
                    if 2*min(b+i-x,a-i)<=longest or 2*o>=b+i:return 10**9
                    base=z+tail-o*(carried+1)+few(n,L,a,b,i,z,0)
                    carry=m-carried
                    carried+=1
                    def item(u,j):
                        thrown=4*(u-j)+(b-1-opp-u)*j if L==4 else 0
                        return q*(base+thrown+2*comb(u,2)-carry*u)-2*p*u
                    cost=[max(item(x,j),item(j,j)) for j in range(min(cap,x)+1)]
                    dp=[max(dp[h-j]+v for j,v in enumerate(cost) if j<=h)for h in range(cap+1)]
            best=max(best,max(dp)-q*save(n,L,A,T,r,s,Q,X,Y))
    return pivot+best
