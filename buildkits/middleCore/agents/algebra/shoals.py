"""Count ordinary witnesses forced by omission of central short cells."""
import current
from functools import cache
@cache
def mandatory(k,a,t,z,e):
    if min(a,t)<=0:return 0
    count=0
    for i in range(min(a,k-1)):
        for j in range(min(t,k-1-i)):
            if not i or not j or (a-i)*(t-j)>z:count+=1
    return max(0,count-e)
@cache
def allowance(n,k,L,r):
    if not r:return current.bounded(n,k,L)
    best=-1
    for g in range(1,k-1):
        if sum(max(0,i-g)for i in range(max(L,3),k))<r:continue
        e=current.extras(g,k)
        for x in range(1,(n+1-g)//2+1):
            rows=[z for z in current.choices(n,k,x,g)if len(z)>=L-2]
            if len(rows)+e>best:best=max(best,current.free(rows)+e)
    if best<0:return -1
    return n-2+int(L==2)+best
