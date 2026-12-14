"""Private pairs beyond the actual pivots in an interior diagram."""
from functools import lru_cache
from math import comb
from double77 import doubled,through,col

def triples(A,T,z,i):
    p=A-1;c=p-i;n=A+T-1
    out=0
    for d in range(-(n//4),n//4+1):
        if not d:continue
        if c>=2*abs(d) and c+2*abs(d)<n:
            l,r=sorted((c+d,c-2*d))
            if l<p<r and (l+1)*(n-r)<=z:out+=1
    return out

@lru_cache(30000)
def terminal(A,T,z,x):
    # Last x right vertices have every left neighbor.
    base=doubled(A,T,z)
    if not x:return base
    a=A-(A-1)//2;b=T-(T-1)//2
    charge=sum(through(A,A-1,v)for v in range(T-x,T))
    best=0
    for i in range(x,min(T-1,x+(z-(A-1)*x)//a)+1):
        I=i-x;P=col(A,T-x,I)
        for j in range(min(A-1,z//b)+1):
            v=z+i*j-(A-1)*x
            if a*I+b*j>v:continue
            Q=col(T,A,j)
            for u in range(max(I*a,v-j*(T-1)),min(I*(A-1),v-j*b)+1):
                best=max(best,charge+P[u]+Q[v-u])
            if v>=(A-1)*I+(T-1)*j:best=max(best,charge+P[-1]+Q[-1])
    return min(base,best)
@lru_cache(120000)
def bill(A,T,z,r,s,Q,e,p=0,q=1,dbg=False):
    n=A+T-1
    m=r+s
    U=(A-Q)*(T-Q) if Q else 0
    if m==0:return 2*q*doubled(A,T,z)
    a=min(A-r,T-s)
    if a*a<=z:return 10**9
    def limit(a,k):
        if not k:return 0
        return min(z//(a-k),(z-U)//(Q-k)if Q else z)
    if m==1:
        l,h=(A,T) if r else (T,A)
        base=z+triples(l,h,z,1)
        v=0
        for x in range(limit(l,1)+1):
            if 2*(h+1-x)<=max(l-2,h):return 10**9
            cnt=min(x,3 if min(h-x,l)**2>e+z else 4)
            charge=base+4*(x-cnt)+2*comb(x,2)-x+max(4,h-1-x)*cnt
            v=max(v,2*q*terminal(l,h,z,x)+q*charge-2*p*x)
        return v
    best=0
    for X in range(limit(A,r)+1):
        Y=min(limit(T,s),(z-X*(A-r))//(T-s-X))
        if Q:Y=min(Y,(z-U-X*(Q-r))//(Q-s))
        if Y<0:continue
        cap=max(m,3 if min(T-X,A-Y)**2>e+z else 4)
        dp=[0]+[-100000]*cap
        carried=0
        for i in range(1,max(r,s)+1):
            for a,b,k,x,opp in ((A,T,r,X,min(s,i-1)),(T,A,s,Y,min(r,i))):
                if i>k:continue
                x=min(x,limit(a,i))
                if 2*(b+i-x)<=max(a-1-i,b-1+i):return 10**9
                base=z+triples(a,b,z,i)
                carry=m-carried
                carried+=1
                def item(u,j):
                    return q*(base+4*(u-j)+2*comb(u,2)-carry*u+(b-1-opp-u)*j)-2*p*u
                cost=[max(item(x,j),item(j,j)) for j in range(min(cap,x)+1)]
                dp=[max(dp[h-j]+v for j,v in enumerate(cost) if j<=h)for h in range(cap+1)]
        if dbg:print('slot',X,Y,dp)
        best=max(best,max(dp))
    return 2*q*doubled(A,T,z)+best

def edge(*args):return bill(*args)//2
