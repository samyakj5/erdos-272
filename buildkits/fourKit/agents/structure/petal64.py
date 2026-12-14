"""Short rows with private pairs at disjoint first roots."""
from functools import lru_cache
from math import comb

@lru_cache(30000)
def slots(n,A,T,z,c,o):
    w=n-o
    width=w-c
    # Upper bounds independent of the exterior split, one term per signed d.
    def cost(m):
        return sum((c+v*d<0 or c+v*d>=w or c+d<0 or c+d>=w)
                   for d in range(-o-c,n-c) if d
                   for v in [m] if -o<=c+v*d<n)
    def first():
        num=0
        for d in range(-(n-1)//4,(n-1)//4+1):
            if not d or c-2*abs(d)<-o or c+2*abs(d)>=n:continue
            l,t=sorted((c+d,c-2*d))
            if l<0 or t>=w or (l<A-1<t and (l+1)*(w-t)<=z):num+=1
        return num
    return first()+cost(4)+cost(6),cost(-2)+cost(-3)+cost(4)+cost(6),cost(-2)+cost(4)

@lru_cache(50000)
def potential(n,A,T,z,r,s):
    d=min(A-r,T-s)
    o=n+1-A-T
    if d<=z or 2*d<=max(A-1+s,T-1+r)+o:return 10**6
    w=n-o
    M=1+r+s
    v=w-1
    # Rich supports disjoint at some root, or globally intersecting.
    disjoint=(o*v)//2+v
    q=min(M,o//2)
    common=q*v+(M-q)*(v//2)
    rich=min((M*o*v)//2,max(disjoint,common))
    cheap=rich+3*(M*o+o*o//4)
    F=M*(o*(n-2)-comb(o,2)+z)-o*comb(M,2)
    peer=M*(z+comb(o,2))
    rare=sum(sum(slots(n,A,T,z,c,o)) for c in range(A-1-r,A+s))
    return (F+peer+rare+cheap)//3
