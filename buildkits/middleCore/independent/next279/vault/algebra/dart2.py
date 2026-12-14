"""Dual regular progressions through one point."""
from dart import *
from itertools import chain
@cache
def bands(n,k,h,c):
    arr=[];allcap=0
    for d in range((n-1)//2,1,-1):
        v=1+(n-1)//d;allcap+=bound_regular(v,h)-bound_regular(v,k)
        l=c//d;r=(n-1-c)//d
        for j in range(max(k,3)-1,min(l+r+1,h-1)):
            for t in range(max(j-r,0),min(j,l)+1):
                arr.append(tuple(range(c-t*d,c,d))+tuple(range(c+d,c+(j-t+1)*d,d)))
    return tuple(sorted(arr,key=lambda row:len(row))),allcap
@cache
def hit(n,k,h,c,cut=-1):
    if h<=max(k,3):return 0
    arr,cap=bands(n,k,h,c)
    val=cap-len(arr)
    sizes=[0]*n
    for U in arr:
        for x in U:sizes[x]+=1
    if val>cut>=0:return val
    val=max(val,cap-sum(sorted(sizes,reverse=True)[:h]))
    if val>cut>=0:return val
    # capacity h
    limit=[0]*n
    for z in (1,3,5,7,10,13,16,20,26,33,44,50,65,80):
        if z*h>=cap-val:break
        use=[z]*n;cnt=0
        for U in arr:
            if all(use[x]for x in U):
                cnt+=1
                for x in U:use[x]-=1
        val=max(val,cap-len(arr)+cnt-z*h)
        if val>cut>=0:return val
    return val
@cache
def loss(n,k,h):
    best=n*n
    for c in range((n-1)//2,-1,-1):
        best=min(best,hit(n,k,h,c,best))
    return best
if __name__=='__main__':
    import low_short as lo
    for n in (120,121,125):
        for k in (3,4,5,6):
            print(n,k, [loss(n,k,h) for h in range(k,11)], flush=True)
    k=3
    f=[]
    for n in range(120,150):
        for h in range(k,11):
            lo.regloss=regloss
            if lo.small(n,k,h):continue
            lo.regloss=lambda a,b,i:regloss(a,b,i)+loss(n,i,h)
            if not lo.small(n,k,h):f.append((n,h))
    print(f)
