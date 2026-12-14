"""Weighted six-position subpatterns in a seven-member."""
from functools import cache
from math import gcd
PAT=(
   ((0,2,3,4,5,6),(1,7),3),
   ((0,1,2,3,4,6),(5,-1),3),
   ((0,2,3,4,6,8),(-2,10),1),
   ((0,2,4,5,6,8),(-2,10),1),
)
@cache
def shape(i):
    x,t=divmod(i,4)
    a,b,_=PAT[t]
    return frozenset(x+j for j in a),frozenset(x+j for j in b)
def val(i):return PAT[i%4][2]
def admissible(i,j):
    a,b=shape(i);c,d=shape(j)
    U=a&c
    if len(U)<=2:return True
    x=min(U);y=max(U)
    g=gcd(*(u-x for u in U))
    T=set(range(x,y+1,g))
    return len(T)<=5 and not T&(b|d) and len(T-a)<=1 and len(T-c)<=1
@cache
def through():
    items=[i for i in range(4*9)if 8 in shape(i)[0]]
    @cache
    def mx(candidates):
        if not candidates:return 0
        x=candidates[-1]
        others=candidates[:-1]
        keep=tuple(y for y in others if len(shape(x)[0]&shape(y)[0])<=2)
        return max(mx(others),val(x)+mx(keep))
    return mx(tuple(items))
@cache
def counts(n):
    values=[0]*7
    curr={0:0}
    for i in range(4*(n-6)):
        nxt={}
        # Use fixed right endpoints to handle different lengths.
        def idx(j):return j-8 if j%4 in (2,3)else j
        ii=idx(i)
        denied=sum(1<<j for j in range(1,36)if not admissible(ii,idx(i+j)))
        for k,v in curr.items():
            x=k>>1
            nxt[x]=max(nxt.get(x,0),v)
            if ii>=0 and not k&1:
                z=(k|denied)>>1
                nxt[z]=max(nxt.get(z,0),v+val(i))
        curr=nxt
        if i%4==3:
            values.append(max(curr.values()))
    return tuple(values)
def allowance(n,h):
    rows=counts(79)
    total=0
    for d in range(1,(n-1)//6+1):
        v=[rows[(n+d-r-1)//d]for r in range(d)]
        assert v==sorted(v,reverse=True)
        total+=min(sum(v),max(sum(v[:3]),v[0]+through()*h))
    return total
TABLE=[0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 15, 23, 33, 42, 54, 71, 90, 107, 131, 146, 154, 167, 182, 187, 192, 199, 206, 214, 214, 219, 219, 219, 219, 219]
@cache
def charge(n,h):
    return allowance(n,h)+sum(TABLE[min((n-1)//g+1,len(TABLE)-1)]for g in range(1,n))
if __name__=='__main__':
    print('Through',through())
    print('Cap',counts(79))
    for n in (42,51,56,61,65,67):print('Cost',n,allowance(n,7),charge(n,7))
