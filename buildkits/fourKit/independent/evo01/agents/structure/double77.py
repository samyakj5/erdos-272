"""Condition the doubling matching on each available exceptional slot."""
from functools import lru_cache,cache
from double67 import doubled as loose

@cache
def through(A,w,b):
    def greed(used):
        seen=used;cost=0
        for i in range(A-w,(A-1)//2+1):
            if not (seen>>i&1 or seen>>(2*i)&1):
                seen|=(1<<i)|(1<<(2*i))
                cost+=1
        return cost
    old=greed(0)
    if b%2 or b>=A or b//2<A-w:return old
    return max(old,1+greed(1<<(b//2)))

@lru_cache(3000)
def col(A,T,i):
    if i==0:return (0,)
    prev=col(A,T,i-1)
    low=A-(A-1)//2
    f=[-10**8]*((A-1)*i+1)
    for w in range(low,A):
        m=through(A,w,T-i)
        for d,x in enumerate(prev):f[d+w]=max(f[d+w],x+m)
    return tuple(f)
@lru_cache(120000)
def exact(A,T,z):
    a=A-(A-1)//2
    b=T-(T-1)//2
    best=0
    for i in range(min(T-1,z//a)+1):
      P=col(A,T,i)
      for j in range(min(A-1,z//b)+1):
        if a*i+b*j-i*j>z:continue
        Q=col(T,A,j)
        v=z+i*j
        for x in range(max(i*a,v-j*(T-1)),min(i*(A-1),v-j*b)+1):
            best=max(best,P[x]+Q[v-x])
        if v>=(A-1)*i+(T-1)*j:best=max(best,P[-1]+Q[-1])
    return min(best,loose(A,T,z))
def doubled(A,T,z):
    if z>300 or min(A,T)<17:return loose(A,T,z)
    return exact(A,T,z)
if __name__=='__main__':
 for A,T,z in [(31,32,172),(31,32,174),(30,32,201),(30,33,172),(32,32,68),(30,32,11)]:print(A,T,z,doubled(A,T,z),loose(A,T,z))
