"""Private pairs beyond the actual pivots in an interior diagram."""
from functools import lru_cache
from math import comb
from double67 import doubled

def triples(A,T,z,i):
    p=A-1;c=p-i;n=A+T-1
    out=0
    for d in range(-(n//4),n//4+1):
        if not d:continue
        if c>=2*abs(d) and c+2*abs(d)<n:
            l,r=sorted((c+d,c-2*d))
            if l<p<r and (l+1)*(n-r)<=z:out+=1
    return out

@lru_cache(120000)
def edge(A,T,z,r,s,Q,e,dbg=False):
    n=A+T-1
    m=r+s
    U=(A-Q)*(T-Q) if Q else 0
    if m==0:return doubled(A,T,z)
    a=min(A-r,T-s)
    if a*a<=z:return 10**5
    def limit(a,k):
        if not k:return 0
        return min(z//(a-k),(z-U)//(Q-k)if Q else z)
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
                if 2*(b+i-x)<=max(a-1-i,b-1+i):return 10**5
                base=z+triples(a,b,z,i)
                carry=m-carried
                carried+=1
                def item(u,j):
                    return base+4*(u-j)+2*comb(u,2)-carry*u+(b-1-opp-u)*j
                cost=[max(item(x,j),item(j,j)) for j in range(min(cap,x)+1)]
                dp=[max(dp[h-j]+v for j,v in enumerate(cost) if j<=h)for h in range(cap+1)]
        if dbg:print('slot',X,Y,dp)
        best=max(best,max(dp))
    return doubled(A,T,z)+best//2
if __name__=='__main__':
 for Q in range(19,31):
    for r,s in [(1,0),(2,0),(3,0),(1,2),(1,3),(2,2)]:
        if 81-Q*(r+s)+r*s>=0:print(Q,r,s,edge(30,32,201,r,s,Q if Q<30 else 0,81))
