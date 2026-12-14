"""Use the long ordinary intervals as a grid on their union."""
from functools import cache,lru_cache
from math import comb,isqrt
from collections import defaultdict
def near(x,y,A,T,z):
    # Number of positions beyond the nearest hits covered together with them.
    assert 1<=x<=A and 1<=y<=T
    a=A+1-x;t=T+1-y
    if a*t<=z:return 0
    u,v=sorted((a,t))
    if z<=u*(v-u):
        missed=z//u
    else:
        missed=u+v-isqrt(4*(u*v-z))
    return max(0,a+t-2-missed)
@cache
def rect(x,y,r):
    return sum(max(0,y-max(0,r-i))for i in range(x))
@cache
def paid(n,q,L,t,w,floor):
    b=(n-1)//q+1
    v=max(0,n-q+1-floor-L+t)
    if b<L:v=min(v,t*max(0,(n-q+1-floor-b)//(L-b)))
    return v
def cell(n,L,j,A,T,x,y,m,z,t):
    r=max(0,L-j)
    u=rect(x,y,r)
    q=x+y+j-1
    if u>m:return None
    a=T+1-max(y,r-x)
    b=A+1-max(x,r-y)
    H=max(0,A-x-(m-u)//a)if a>0 else 0
    K=max(0,T-y-(m-u)//b)if b>0 else 0
    covered=max(near(x,y,A,T,z),H+K)
    floor=max(covered-covered//q,H-H//q+K-K//q)
    return q,paid(n,q,L,t,A+T+j,floor),q-1+floor
def limits(n,L,j,A,T,m,z,t):
    base=0
    free=[]
    debts=defaultdict(list)
    for x in range(1,A+1):
        for y in range(1,T+1):
            v=cell(n,L,j,A,T,x,y,m,z,t)
            if v is None:break
            q,score,r=v
            debts[q].append((score,r))
            if q<=L:base+=score
            else:free.append(score)
    return base+sum(sorted(free,reverse=True)[:m])
@lru_cache(100000)
def total(n,L,w,a,z,t,cost):
    if a<=0:return 10**6
    top=-1
    for j in range(1,w+1):
        r=max(0,L-j)
        for A in range((w-j)//2,-1,-1):
            T=w-j-A
            m=rect(A+1,T+1,r)-a
            if m<0:break
            if j>=len(cost):return 10**6
            v=cost[j]
            if A:v+=limits(n,L,j,A,T,m,z,t)
            top=max(top,v)
    return top
