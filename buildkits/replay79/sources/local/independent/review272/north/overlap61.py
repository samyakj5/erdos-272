"""Weighted row and column budgets in a field with unequal cutoffs."""
from functools import lru_cache
from math import comb,isqrt
import third61,field6plus,field6

def paircap(A,T,c,d,z,h):
    # A,T count arms beyond selected roots. c,d are retained prefixes.
    if c>d:A,T,c,d=T,A,d,c
    assert 0<c<A and 0<d<T
    x=A-c;y=T-d
    # Empty overlap. The terminal corner has area at least
    # x p + y q - pq, where p,q are the mean degrees on the two prefixes.
    u=min(A,T);v=max(A,T)
    if u*v<=z:return field6.INF
    if z<=u*(v-u):empty=h*z//u
    else:empty=h*(u+v)-isqrt(4*h*h*(u*v-z))
    if z<(x+1)*(y+1):return empty
    # If both prefixes share uncovered cells the full corner is present.
    N=x*y
    P=z+N-isqrt(4*z*N)
    coefficient=max(0,c*c-(d-c)*x)
    shared=h*((z-N)*c*d+P*coefficient)//(c*c*d)
    return max(empty,shared)

@lru_cache(90000)
def clipped(n,A,T,o,z,e):
    assert 60<=n<=62
    left=field6plus.cutoff(A,T,z,e)
    right=field6plus.cutoff(T,A,z,e)
    if left*right<=e or e//right>=left-1 or e//left>=right-1:return field6.INF
    def root(u,l):
        top=min(n-1-l,o+(z//u if u else 0))
        w=min(top,max(o,n-1-l-u))
        m=w*(n-2-l)-comb(w,2)+z-u*max(0,w-o)
        return min((m+(n-1)//6)//2,(m+66)//3)
    pivot=root(0,0)
    answer=0
    for r in range(e//right+1):
        for s in range((e-r*right)//(left-r)+1):
            h=e-r*right-s*left+r*s
            total=pivot+h*o+paircap(A-1-r,T-1-s,left-1-r,right-1-s,z,h)
            for i in range(1,r+1):total+=root(A-i,i+min(s,i-1))
            for j in range(1,s+1):total+=root(T-j,j+min(r,j))
            answer=max(answer,total)
    return answer
def install():
    import field
    third61.install()
    previous=field.raysweep
    def upper(X,t):
        raw=previous(X,t)
        if t!=2 or X.B.lower()<6 or X.B.N!=X.B.M or not 60<=X.B.N<=62:return raw
        G=X.G
        return min(raw,clipped(X.B.N,X.A,X.T,G.hi,G.hz,G.he))
    field.raysweep=upper
if __name__=='__main__':
    for row in ((61,27,31,4,120,104),(61,25,32,5,135,64),(61,27,31,4,129,77),(61,26,31,5,96,78),(61,25,34,3,197,50)):
        print(row,field6.clipped(*row),field6plus.clipped(*row),third61.clipped(*row),clipped(*row))

