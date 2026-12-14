"""Simultaneous dual on short APs, with distinct costs per pivot-partner pair."""
from tether import *
import witnesshub as wh
from center import widthc
from functools import lru_cache
from math import isqrt
@cache
def excess(n,g):
    # For a covered pair at gap g, at most this much over the number of clipped sites.
    a=wh.inflation(n)
    return tuple(min(w*widthc(g),sum(a[d]*((w+2*d-2)//d)for d in wh.div[g]))for w in range(n+1))
@cache
def angles(n,c):
    return tuple((x,abs(x-c),min(n-max(c,x),min(c,x)+1),excess(n,abs(x-c))) for x in range(n)if x!=c)
def rates(n,c,o,z,h):
    s=[0]*n
    for x,g,K0,F in angles(n,c):
        u=K0-o
        if u<=0:continue
        v=max(u,n+1-o-g-u)
        r=u*v-z
        if r<=0:continue
        w=o+(z//u if z<=u*(v-u)else u+v-1-isqrt(4*r-1))
        if w<n:
            s[x]=max(0,n-1-h-w-F[w])
    return s
@cache
def shape(n,k,h):
    info=[]
    for c in range((n+1)//2):
        arr,cap=bands(n,k,h,c)
        counts=[0]*n
        for e in arr:
            for x in e:counts[x]+=1
        info.append((hit(n,k,h,c),c,cap-len(arr),counts,arr))
    return tuple(sorted(info))
@lru_cache(160000)
def check(n,k,h,o,z,dbg=False):
    best=n*n
    for mn,c,v,counts,rows in shape(n,k,h):
        if mn>=best:break
        r=rates(n,c,o,z,h)
        mark=[1 if r[x]>=counts[x] else 0 for x in range(n)]
        value=v
        use=r[:]
        for e in rows:
            if all(mark[x] or use[x] for x in e):
                value+=1
                for x in e:use[x]-=1
                if value>=best:break
        value=max(value,mn)
        if value<best:
            if dbg:print(c,mn,v,value)
            best=value
    return best
if __name__=='__main__':
 for n,k,h,o,z in [(106,4,10,1,202),(106,5,10,0,535),(100,4,10,1,283),(95,4,10,1,370),(80,5,10,1,404),(80,3,10,1,351),(89,3,9,2,267)]:
    print(n,k,h,o,z,loss(n,k,h),dual(n,k,h,o,z),check(n,k,h,o,z),flush=True)

