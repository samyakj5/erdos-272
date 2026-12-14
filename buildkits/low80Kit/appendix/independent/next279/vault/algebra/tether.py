from functools import cache
from math import isqrt
from dart2 import bands,hit,loss
from center import capray
@cache
def data(n,k,h,c):
    rows,cap=bands(n,k,h,c)
    Q=[]
    for E in rows:
        b=min(min(E),n-1-max(E),c,n-1-c)
        Q.append((b,E))
    return sorted(Q,reverse=True),cap
@cache
def prep(n,k,h):
    # Each b trims that many points at either end. Value j records how many partners may be interior.
    m=(n-1)//2
    res=[[10**6]*(h+1)for _ in range(m+1)]
    for c in range(m+1):
        rows,cap=data(n,k,h,c)
        mn=max(hit(n,k,h,c),cap-len(rows))
        w=[0]*n;t=0
        for b in range(m,-1,-1):
            while t<len(rows) and rows[t][0]>=b:
                for v in rows[t][1]:w[v]+=1
                t+=1
            value=cap-len(rows)+t
            for j,v in enumerate([0]+sorted(w,reverse=True)[:h]):
                value-=v
                if j==0 or c>=b:res[b][j]=min(res[b][j],max(value,mn))
    return res
@cache
def dual(n,k,h,o,z):
    best=loss(n,k,h)
    for b,cuts in enumerate(prep(n,k,h)):
        r=b+1-o
        if r<=0 or r*r<=z:continue
        # The two sets of hidden partners within the ordinary span have total at most u.
        u=2*r-isqrt(4*(r*r-z)-1)-1
        w=capray(max(1,n-1-2*b))
        delta=max(0,n-1-h-w*(o+u))
        best=max(best,min(v+j*delta for j,v in enumerate(cuts)))
    return best
if __name__=='__main__':
 for n,k in [(115,4),(105,4),(95,4),(80,4),(110,5),(100,5),(105,6),(100,3)]:
    print(n,k,loss(n,k,10),[dual(n,k,10,o,z)for o,z in [(1,80),(2,140),(0,240),(0,380),(3,550),(0,800)]],flush=True)

