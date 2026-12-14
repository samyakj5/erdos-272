from functools import lru_cache
@lru_cache(40000)
def possible(A,B,z,e,w,span):
    out=[]
    if B<=w+1:return tuple(out)
    for i in range(1,A):
        b=min(B-1,z//i)
        if b<=w:break
        if (A-i)*(B-b)>e:continue
        if e*b < b*(A-i)*(B-b)+w*(b*A-z):
            q=w+1
            if e*q < q*(A-i)*(B-q)+w*(q*A-z):continue
        out.append(max(0,w+span+1-b))
    return tuple(out)
@lru_cache(40000)
def interior(A,B,o,z,e,w,span):
    l=possible(A,B,z,e,w,span)
    r=possible(B,A,z,e,w,span)
    if not l or not r:return sum(t<=o for t in l+r)
    return max(sum(t<=x for t in l)+sum(t<=o-x for t in r) for x in range(o+1))
