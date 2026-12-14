"""Nearest groups with separate left- and right-degree budgets, h=k=4."""
from collections import defaultdict
from functools import lru_cache

@lru_cache(20000)
def tally(A,T,Q,r,s,H,D,L,o):
    fees=defaultdict(list);half=[];mult=[];free=[]
    for i in range(r+1,Q):
        for j in range(s+1,min(Q,s+1+H//(i-r))):
            g=i+j
            if i+(L-3)*g<A+o:fees[g].append(i)
            if T<=j+g<T+o:
                free.append(i)
            elif not g%2 and j+g<T and (L<=4 or i+g<A+o or T<=j+2*g<T+o):
                half.append((i,T-j-g//2))
            if 2*(T-Q)>T-j:mult.append((i,(T-j)//2))
    a=[];b=[]
    for u in range(D+1):
        widths=[min(T-Q,u//(Q-i))for i in range(Q)]
        first=sum(max(widths[v[-1]],min(4,sum(widths[i]>0 for i in v)))for v in fees.values())
        first+=sum(widths[i]>=y for i,y in half)+sum(widths[i] for i in free)
        second=sum(max(0,widths[i]-y)for i,y in mult)
        a.append(first)
        b.append(first+second)
    return a,b

@lru_cache(20000)
def cut(A,T,Q,r,s,H,D,b,used,L,o,ext):
    M,N=tally(A,T,Q,r,s,H,D,L,o)
    X,Y=tally(T,A,Q,s,r,H,D,L,o)
    a=Q-r-1;c=Q-s-1
    W=[H*u//a for u in range(D+1)];Z=[H*u//c for u in range(D+1)]
    ans=10**9;diff=o*H-ext
    for d in range(max(0,D-used),D+1):
        cost=max(min((W[u]+Z[d-u]+M[u]+X[d-u])//2,N[u]+Z[d-u]+diff,Y[d-u]+W[u]+diff)for u in range(d+1))
        ans=min(ans,H*d-b*cost)
    return max(0,ans)
