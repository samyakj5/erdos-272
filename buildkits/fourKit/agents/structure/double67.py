"""Match doubled distances in crooked traces through a common ordinary pivot."""
from functools import lru_cache,cache
@cache
def matching(A,w):
    # Vertices from A-w to A-1, match i to 2*i greedily.
    seen=0;cost=0
    for i in range(A-w,(A-1)//2+1):
        if not seen>>i&1:
            seen|=1<<(2*i)
            cost+=1
    return cost
@cache
def columns(A,t):
    if t==0:return (0,)
    prev=columns(A,t-1)
    low=A-(A-1)//2
    f=[-10**8]*((A-1)*t+1)
    for w in range(low,A):
        m=matching(A,w)
        for d,x in enumerate(prev):f[d+w]=max(f[d+w],x+m)
    return tuple(f)
@lru_cache(100000)
def doubled(A,T,z):
    a=A-(A-1)//2
    b=T-(T-1)//2
    best=0
    for i in range(min(T-1,z//a)+1):
      P=columns(A,i)
      for j in range(min(A-1,z//b)+1):
        if a*i+b*j-i*j>z:continue
        Q=columns(T,j)
        v=z+i*j
        for x in range(max(i*a,v-j*(T-1)),min(i*(A-1),v-j*b)+1):
            best=max(best,P[x]+Q[v-x])
        if v>=(A-1)*i+(T-1)*j:best=max(best,P[-1]+Q[-1])
    def exceptional(A,T):
        return sum((A-x)*(T-2*x)<=z for x in range(1,min(A,T)//2+1)if 2*x<min(A,T))
    return best+exceptional(A,T)+exceptional(T,A)
if __name__=='__main__':
 for A,T,z in [(31,32,172),(31,32,174),(30,32,201),(30,33,172),(32,32,68),(30,32,11)]:print(A,T,z,doubled(A,T,z))
