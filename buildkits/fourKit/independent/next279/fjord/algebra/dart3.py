"""Uniform fractional cover with a per-step loss for choosing the residue of c."""
from dart2 import bands,hit,bound_regular
from functools import cache,lru_cache
from math import gcd
@cache
def long(v,h):
 return max(0,(v+1)**2//4-3-bound_regular(v,h))
@cache
def detail(n,k,h,c):
 ans=[]
 for d in range((n-1)//2,1,-1):
    v=(n-1)//d+1
    l=c//d;r=(n-1-c)//d
    pen=long(v,h)-long(l+r+1,h)
    rows=[]
    for j in range(max(k,3)-1,min(l+r+1,h-1)):
        for t in range(max(j-r,0),min(j,l)+1):
            rows.append(tuple(range(c-t*d,c,d))+tuple(range(c+d,c+(j-t+1)*d,d)))
    if len(rows)>pen:ans.append((rows,pen,d))
 return ans
@lru_cache(30000)
def price(n,k,h,c,f=0):
 if h<=max(k,3):return 0
 cap=bands(n,k,h,c)[1]
 arr=detail(n,k,h,c)
 # penalize arbitrarily chosen eligible short intervals first
 best=0
 for mode in (1,2,3):
    cols=[]
    for rows,pen,d in arr:
        rows=[u for u in rows if u[-1]>=f]
        if len(rows)<=pen:continue
        cols.append((rows,pen,d))
    order=[(i,row) for i,(rows,pen,d) in enumerate(cols) for row in rows]
    freq=[0]*n
    for _,row in order:
        for x in row:freq[x]+=1
    if mode==1:order.sort(key=lambda p:len(p[1]))
    elif mode==2:order.sort(key=lambda p:(len(p[1]),max(freq[x]for x in p[1]),sum(freq[x]for x in p[1])))
    else:order.sort(key=lambda p:(max(freq[x]for x in p[1]),len(p[1])))
    start=sum(len(rows)-pen for rows,pen,d in cols)
    cap1=start
    for z in (1,2,3,4,5,6,7,8,9,10,12,14,16,18,20,23,26,30,34,40,47,55,65,77,94,120):
        if z*h>=cap1:break
        units=[len(rows)-pen for rows,pen,d in cols]
        cost=start+z*h
        use=[z]*n
        for i,row in order:
            if units[i] and all(use[x]for x in row):
                units[i]-=1
                for x in row:use[x]-=1
                cost-=1
        cap1=min(cap1,cost)
    best=max(best,cap-cap1)
 return max(best,hit(n,k,h,c))

@cache
def loss(n,k,h):
 return min(price(n,k,h,c)for c in range((n+1)//2))

