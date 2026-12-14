"""Improved lower bound on the number of crooked members missing a centre."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
from age import *
from itertools import combinations
table={}
for line in (here/'boost119.tab').read_text().splitlines():
    u,w,*bs=map(int,line.split())
    assert len(bs)==2+max(0,min(w,75)-10)
    table.setdefault(u,{})[w]=bs
@cache
def lists(n,t):
    assert t<=14
    N=n-1
    out=[(0,())]
    for B in medium.families(t):
        D=sum(comb(max(0,n//v-1),2) for v in B)
        D-=sum(comb(N//(v*w),2) for v,w in combinations(B,2))
        H=sum((N//(v*z))*(N//(w*z)) for v,w,z in combinations(B,3))
        steps=tuple(d for d in range(1,t+1) if any(d%v==0 for v in B))
        out.append((100*(H-D),steps))
    return out
@cache
def scaled(n,h,u):
    N=n-1
    t=N//(h-1)
    sumA=sumB=0
    diffA=[0]
    diffB=[0]
    for d in range(1,N//2+1):
        w=N//d
        costs=table[u][w]
        a,b=costs[:2]
        if w>=h:b=max(b,min(costs[h-9],b+u*medium.f(h,w)))
        sumA+=a
        sumB+=b
        if d<=t:
            fee=u*medium.f(h,w+1)
            diffA.append(fee-a)
            diffB.append(fee-b)
    E=max(z+max(sumA+sum(diffA[d] for d in J),sumB+sum(diffB[d] for d in J)) for z,J in lists(n,t))
    return n+N//4-1+((u-100)*comb(N-h,2)-E)//u
@cache
def boost(n,h):
    assert 80<=n<=119 and 11<=h<=n//2+1
    return max(scaled(n,h,u) for u in table)
if __name__=='__main__':
 for n in (120,130,140,149):
    print('N',n)
    for h in (11,13,15,17,20,25,30,35,40,45,50,55,60):
        print(n,h,lower(n,h), boost(n,h), *(scaled(n,h,u) for u in table))
