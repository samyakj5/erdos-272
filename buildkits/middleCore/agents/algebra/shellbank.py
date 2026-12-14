"""Remove the covered grid positions from both intersecting classes."""
from coral import *
import coral
from collections import defaultdict
@lru_cache(10000)
def packed(n,L,j,d,m,t):
    result=[]
    for (D,rem,plain),(_,_,input_items) in zip(bottom(n,L,j,d,m,t),fk.pre(n,L,j,d,m)):
        reduced=plain[:];free={}
        exclude={}
        for i in range(0,len(plain),5):
            if not plain[i]:continue
            q=plain[i+3]//d
            r=n-2+fk.fee(n,d,q)-input_items[i]
            assert q-1<=r<n
            exclude[q]=min(exclude.get(q,r),r)
        for i in range(0,len(plain),5):
            if not plain[i]:continue
            q=plain[i+3]//d
            b=hull(n,d,q);r=exclude[q]
            l=r//(q-1)
            outside=r-(r+q-2)//(q-1)
            h=max(0,b-l)+isqrt(max(0,n-2*b+2-outside))
            reduced[i]=min(plain[i],t*h)
            free[q]=max(free.get(q,0),plain[i]-reduced[i])
        result.append((D,rem,plain,reduced,sum(free.values())))
    return result
coral.paircuts=packed
