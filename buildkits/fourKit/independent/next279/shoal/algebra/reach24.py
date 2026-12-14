"""Enforce intersection with ordinary cells simultaneously with the missing-interval triangle."""
from functools import lru_cache,cache
from math import isqrt
import dart2
from bisect import bisect_left
@cache
def forced(h,D,r):
 return sum(min(r,h-1-i) for i in range(min(r,D,h-1)))
@lru_cache(120000)
def allow(h,r,e,left,right,D):
 if D>=h-1:
    return left*right+forced(h,D,r)-sum(min(right,h-1-i)for i in range(min(h-1,left)))<=e
 return left*right+forced(h,D,r)-sum(min(right,h-1-i)for i in range(min(D,h-1,left)))<=e
def cost(n,k,h,c,pc,r,e,best):
    # pc is a lower bound on p, all pc>c. A short AP through c reaches at least
    # pc-u, since otherwise the forced rectangle and triangle use >e.
    D=min(h-1,max(0,pc-c));v=forced(h,D,r)
    if v>e:return n*n
    if D==0 or r*r<=e:return dart2.hit(n,k,h,c)
    u=min(r-1,e//r)
    while not allow(h,r,e,u,r,D): u-=1
    return extent(n,k,h,c,max(0,pc-u))
@cache
def extent(n,k,h,c,f):
    arr,cap=dart2.bands(n,k,h,c)
    if f<=c:return dart2.hit(n,k,h,c)
    rows=[row for row in arr if row[-1]>=f]
    return max(dart2.hit(n,k,h,c),prune(n,h,rows,cap))
def prune(n,h,rows,cap):
    costs=[0]*n
    for row in rows:
        for x in row:costs[x]+=1
    cost=min(len(rows),sum(sorted(costs,reverse=True)[:h]))
    for price in (1,2,4,7,10,13,16,20,25,32,40,50):
        if price*h>=cost:break
        use=[price]*n
        R=price*h
        for row in rows:
            if all(use[x]for x in row):
                for x in row:use[x]-=1
            else:
                R+=1
                if R>=cost:break
        cost=min(cost,R)
    return cap-cost

