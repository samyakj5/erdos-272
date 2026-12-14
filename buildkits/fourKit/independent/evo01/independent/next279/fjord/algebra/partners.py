"""Shared short witness for exterior first hit prices."""
from field import *
import toll
from itertools import accumulate

@cache
def cumulative(M,t):
    q=[0]*M
    if t>1:
        for c,ds,g in toll.ideals(M,t):
            assert c%120==0
            q[g]=max(q[g],c//120)
    return tuple(accumulate(q))

@lru_cache(3000)
def uniform(M,o,t):
    q=cumulative(M,t)
    ans=[0]*(1+max(10,2*M//25))
    for l in range(o//2+1):
        r=M-o+l
        fee=[]
        for y in range(M):
            if y<l:a=q[r-1-y]-q[l-1-y]
            elif y<r:a=q[y-l]+q[r-1-y]
            else:a=q[y-l]-q[y-r]
            fee.append(q[y]+q[M-1-y]-a)
        fee.sort(reverse=True)
        z=0
        for j in range(1,len(ans)):
            z+=fee[j-1];ans[j]=max(ans[j],z)
    return tuple(ans)

@lru_cache(100000)
def expense(N,M,k,V,t,o,b):
    if not o:return 0
    U=uniform(M,min(M,o+M-N),t)[b]
    R=min(b,o)
    # As more roots belong to Y the bound cannot drop, since C_t(k) >= C_t(b).
    return ((o-R)*star(M,1,b)+R*star(M,t,k)+star(M,t,V)-star(M,t,k)
           +min(U,(o-R)*(star(M,t,b)-star(M,1,b))))

def frontier(B,o,t):
    def term(b,r):return expense(B.N,B.M,B.K,B.V,t,o,b),r
    if B.branch==2:return (term(B.K,0),)
    return (term(B.K,gain(B)),term(B.K-1,shortgain(B)),term(B.K-2,0))
