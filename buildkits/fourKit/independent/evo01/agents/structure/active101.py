from functools import lru_cache
from active99 import none
@lru_cache(4000)
def ok(r,s,a,b,h2,h3,h5=-1):
    return tuple(tuple(int(not (((r+i+s+j)%2==0 and (r+i)%2!=h2) or ((r+i+s+j)%3==0 and (r+i)%3!=h3) or (h5>=0 and (r+i+s+j)%5==0 and (r+i)%5!=h5)))for j in range(1,b+1))for i in range(1,a+1))
def best(H,f):
    # recurrence on suffix, j upper bound size of current row
    b=len(f[0]);N=min(len(f),H)
    table=[[0]*(H+1)for _ in range(b+1)]
    for i in range(N,0,-1):
        nxt=[[0]*(H+1)]
        cur=0
        for j in range(1,min(b,H//i)+1):
            cur+=f[i-1][j-1]
            old=nxt[-1];prev=table[min(j,len(table)-1)];row=old.copy()
            for u in range(j,H+1-(i-1)*j):
                alt=prev[u-j]+cur
                if alt>old[u]:row[u]=alt
            nxt.append(row)
        table=nxt
    return table[-1][H]

@lru_cache(40000)
def price(Q,r,s,H,m=3):
    return max(best(H,ok(r,s,Q-1-r,Q-1-s,i,j,h))for i in range(2)for j in range(3)for h in (range(5)if m==5 else [-1]))

@lru_cache(15000)
def extent(n,L,o,A,T,Q,r,s,e,H,ext,surplus,wet,dry,D,cut,b,limit):
    need=(wet+2*(H*D-cut))//(2*b)
    old=need+ext
    raw=(dry+2*(H*D-cut))//(2*b)+ext
    d2=none(n,L,A,T,Q,2);d3=none(n,L,A,T,Q,3)
    if raw-min(d2,d3)>limit:return False
    for m in (3,5):
        if m==5:
            d5=none(n,L,A,T,Q,5)
            if (old if r+s<4 else raw)-d5>limit:return False
        x=price(Q,r,s,H,m)
        if need+(o*x+min(o*x,surplus)+1)//2<=limit:return True
    return False
