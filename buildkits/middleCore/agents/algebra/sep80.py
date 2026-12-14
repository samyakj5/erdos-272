"""Endpoint test on each side with exact masks of possible labels."""
from functools import lru_cache

def side(a,t,o,z,e,d,L,W,w):
    # Triples (priority count, i, missing width) for far-rectangle tests.
    mandatory=W-o
    strength=(L-2)*d+1-o
    out=[]
    for i in range(1,a):
        low=max(mandatory,t-d-e//(a-i))
        if a>=2*d and i<=a-2*d:
            low=max(low,strength)
        if low<=w-a and i*low<=z:
            out.append((len(out)+1,i,low))
    return out
@lru_cache(200000)
def single(n,a,t,o,z,e,d,L,W,w):
    if min(a,t)<=0 or o>=W or o>=(L-3)*d+1:return n
    left=side(a,t,o,z,e,d,L,W,w)
    right=side(t,a,o,z,e,d,L,W,w)
    if len(left)>len(right):left,right=right,left
    best=len(right)
    for p,i,r in reversed(left):
        if p+len(right)<=best:break
        for q,j,s in reversed(right):
            if p+q<=best:break
            if i*r+j*s-min(i,s)*min(j,r)<=z:
                best=p+q;break
    return n+1-a-t+best
