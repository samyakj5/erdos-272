from functools import lru_cache

def heights(a,b,z,e,d,L,v):
    strength=min((L-2)*d+1-v,b-2*d)
    if strength<=0:return None
    return [(i,max(strength,b-d-e//(a-i))) for i in range(1,a) if i*max(strength,b-d-e//(a-i))<=z]

@lru_cache(100000)
def single(n,a,b,z,e,d,L):
    o=n+1-a-b
    if min(a,b)<3*d or not 0<=o<(L-3)*d+1:return n
    left=heights(a,b,z,e,d,L,o)
    right=heights(b,a,z,e,d,L,o)
    if left is None or right is None:return n
    best=max(len(left),len(right))
    for k in range(len(left)-1,-1,-1):
        if k+1+len(right)<=best:break
        i,v=left[k]
        for q in range(len(right)-1,-1,-1):
            if k+q+2<=best:break
            j,u=right[q]
            if i*v+j*u-min(i,u)*min(j,v)<=z:
                best=k+q+2;break
    return o+best
