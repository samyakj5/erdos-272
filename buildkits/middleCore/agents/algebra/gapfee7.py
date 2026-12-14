"""Offset family fee for size seven."""
from functools import cache
from math import gcd
TABLES={22: [0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 15, 23, 30, 40, 52, 61, 74, 81, 91, 99, 100, 109, 115, 115, 115, 121], 23: [0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 15, 23, 32, 41, 52, 66, 78, 91, 101, 109, 118, 131, 135, 139, 144, 148, 149, 153, 153, 153, 153, 153, 153, 153]}
def shape(i):
    x,r=divmod(i,2); hole=(1,5)[r]
    return {x+u for u in range(7)if u!=hole}, {x+hole,x+(7,-1)[r]}
def ok(i,j):
    a,b=shape(i);c,d=shape(j)
    U=a&c
    if len(U)<=2:return True
    x=min(U);y=max(U)
    g=gcd(*(u-x for u in U))
    T=set(range(x,y+1,g))
    return len(T)<=5 and not T&(b|d) and len(T-a)<=1 and len(T-c)<=1
@cache
def byline(n):
    values=[0]*7
    curr={0:0}
    for i in range(2*(n-6)):
        nxt={}
        denied=sum(1<<(j-1)for j in range(1,min(i,13)+1)if not ok(i-j,i))
        for k,v in curr.items():
            x=(2*k)%8192
            nxt[x]=max(nxt.get(x,0),v)
            if not denied&k:nxt[x+1]=max(nxt.get(x+1,0),v+1)
        curr=nxt
        if i%2:values.append(max(curr.values()))
    return values
def allowance(n,h):
    t=byline(n)
    fees=[]
    for d in range(1,(n-1)//6+1):
        R=[t[(n+d-r-1)//d]for r in range(d)]
        C=max(sum(R[:3]),R[0]+2*h)
        fees.append(min(C,sum(R)))
    return sum(fees),fees

@cache
def charge(n,h,q):
    T=TABLES[q]
    return (q-21)*allowance(n,h)[0]+sum(T[min((n-1)//g+1,len(T)-1)]for g in range(1,n))
