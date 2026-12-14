from functools import lru_cache
from cloud56 import cap,pen
@lru_cache(50000)
def none(n,L,A,T,Q,d):
    top=0
    for left in range(n+2-A-T):
        p=left+A-1
        for h in range(d):
            def low(i):return max(0,(i+d-1-h)//d)
            v=low(n);a=low(p-Q+1);b=low(p+Q);w=b-a
            for i,t in enumerate(pen(v,L)):
                val=cap(v,L)-t
                if a<=i<b:val-=cap(w,L)-pen(w,L)[i-a]
                top=max(top,val)
    return cap((n+d-1)//d,L)-top
@lru_cache(50000)
def count2(Q,r,s,H):
    a=Q-1-r;b=Q-1-s
    c=max(a,b) if (r+s)%2 else a+b-1
    return H-max(0,(H-c+3)//4)
