"""Project the degree layers themselves onto permitted nearest groups."""
from functools import lru_cache
from proj104 import ok,best,credit
from active99 import none

@lru_cache(5000)
def layers(Q,r,s,H,a2,a3,a5,x,flip):
    f=ok(Q,r,s,a2,a3,a5)
    if flip:f=tuple(zip(*f))
    a=len(f);b=len(f[0])
    P=[[0]*(b+1)]
    for row in f:
        cur=0;z=[0]
        for j,y in enumerate(row,1):
            cur+=y
            z.append(P[-1][j]+cur)
        P.append(z)
    res=[0]
    for t in range(1,a+1):
        i=a-t
        u=min(b,H//(i+1))
        raw=max(min(H-i*v,min(x,P[-1][v])-P[i][v])for v in range(u+1))
        res.append(min(raw,t*H//a))
    return tuple(res)
@lru_cache(6000)
def combine(layers,D):
    arr=[0]*(D+1)
    for cost,count in layers:
        a=len(cost)-1
        positive=next((i for i in range(a+1)if cost[i]),a+1)
        if positive>a:continue
        if count>=D//positive:
            for i in range(positive,a+1):
                for d in range(i,D+1):
                    v=arr[d-i]+cost[i]
                    if v>arr[d]:arr[d]=v
        else:
            for _ in range(count):
                for d in range(D,positive-1,-1):
                    v=max(arr[d-i]+cost[i]for i in range(positive,min(a,d)+1))
                    if v>arr[d]:arr[d]=v
    return tuple(arr)
@lru_cache(60000)
def fit(Q,r,s,H,a2,a3,a5):
    return best(H,ok(Q,r,s,a2,a3,a5))
def trial(n,L,A,T,Q,r,s,e,H,ext,surplus,wet,dry,D,cut,b,limit,dbg=False):
    assert H
    o=n+1-A-T
    raw=(dry+2*(H*D-cut))//(2*b)+ext
    old=(wet+2*(H*D-cut))//(2*b)+ext
    d2=none(n,L,A,T,Q,2);d3=none(n,L,A,T,Q,3);d5=none(n,L,A,T,Q,5)
    if raw-min(d2,d3)>limit:return False
    five=(old if r+s<4 else raw)-d5<=limit
    low=max(0,D-r*min(T-Q,D//(Q-r))-s*min(A-Q,D//(Q-s)))
    choices=[(fit(Q,r,s,H,i,j,k),i,j,k)for i in range(2)for j in range(3)for k in (range(5)if five else [-1])]
    for x,i,j,k in sorted(choices,reverse=True):
        if not x:continue
        tail=(o*x+min(o*x,surplus,credit(Q,r,s,H,e,o,x))+1)//2
        if (wet+2*(H*D-cut))//(2*b)+tail<=limit:continue
        right=layers(Q,r,s,H,i,j,k,x,False)
        left=layers(Q,r,s,H,i,j,k,x,True)
        pay=combine(((right,T-Q),(left,A-Q)),D)
        pen=min(H*u-b*v for u,v in enumerate(pay)if u>=low)
        answer=(wet+2*(H*D-max(cut,pen)))//(2*b)+tail
        if dbg:print('projection',Q,r,s,(i,j,k),x,tail,pen//b,cut//b,answer,limit)
        if answer>limit:return False
    return True
