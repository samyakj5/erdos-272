"""Use prime-grid projection and separate short-member reserves."""
from structured import *
import structured as structural
import strong_box as SB
from highpaired import mixed_charges
from tworoot import width,missing,pool,P,virtual
from fractions import Fraction
assert sum(Fraction(1,p**3) for p in P)<=Fraction(7,40)

@lru_cache(100000)
def coverage(w,z,A,cut):
    B=comb(w,3)-missing(w,min(z,S.m(w)-A))
    return B+max(0,cut-min(pool(w),7*B//40))

@lru_cache(40000)
def projected(N,M,G):
    cut=min(virtual(n) for n in range(N,M+1))
    A=max(0,S.m(N)-(G.D//4-3))
    if A>S.m(M):return None
    D=S.m(M)-A
    lo=max(0,width(A),N-G.hi);hi=M-G.lo
    if lo>hi:return None
    V=comb(M,3)-max(cut,min(coverage(w,G.hz,A,cut) for w in range(lo,hi+1)))
    return V,D

@lru_cache(2000)
def basecost(N,M,k,q):
    return min(q*(S.goal(n)-S.M(n)-n+2)+S.loss(n,q,k) for n in range(N,M+1))

mixedcharges=lru_cache(30000)(mixed_charges)
def price(B,G,j,nextsize=False):
    N=B.N;M=B.M;k=B.K
    assert 11<=k<=j<=17 and j in S.Q
    if nextsize:assert B.branch==2 and j==k+1
    q=S.Q[j]
    region=projected(N,M,G)
    if not region:return -1
    V,D=region
    base=basecost(N,M,k,q)
    def W(l):
        return Geometry(Improved(N,M,l,l,l,l),G,2).near(1)
    def fee(l):return S.Q[l]-comb(l-1,2)+(l-1)//2
    if k==j or nextsize:
        extra=fee(j)*W(j)+SB.charges12(M,j,D)
        if nextsize:extra+=2*q
    else:
        assert k>=12 and j<=B.H
        R=comb(M-1,2)-comb(M-1-B.V,2)-(M-2)
        extra=fee(k)*W(k)+max(0,fee(j)-fee(k))*W(j)+mixedcharges(M,k,j,D)+(q-S.Q[k])*R
    return 4*((V+extra-base)//q+2)+1

original_power=power
@lru_cache(20000)
def full_power(B,t):
    M=B.M;k=B.K;h=B.V
    # The cost can use the entire gain apart from <= k short members,
    # unless a pair of shorter witnesses gives one of these cheaper choices.
    terms=[original_power(B,t)-t*(gain(B)-k)]
    terms.extend(cover_two(M,k,h,t,j,k-2,k) for j in range(1,k-2))
    terms.extend(cover_two(M,k,h,t,j,k-1,k-1)-t*shortgain(B) for j in range(2,k-2))
    c=star(M,t,k)
    j=k-2
    for b in range(1,j):
        v=star(M,t,h)+(b-1)*c-k*comb(b,2)+(j-b)*star(M,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        terms.append(v+star(M,t,1)-j-t*shortgain(B))
    return max(terms)
structural.power=full_power

def focused(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    alt=(INF,0,'skip')
    if level and B.K>=11:
        v=INF
        if B.branch==2:
            v=min(v,price(B,G,B.K+1,True))
        if B.K>=12:
            v=min(v,price(B,G,B.K))
            if B.H>B.K:
                v=min(v,price(B,G,B.H))
        if v<G.D:
            alt=((v+B.budget4())//4+1,0,'projection')
            if early is not None and alt[0]<=early:return alt
    return min(alt,structured(B,G,limit,level,refined,dbg,early))
verifier.estimate=focused
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for B,G in failed14():
            print(B,G.minimum(B.N),(B.budget4()+G.minimum(B.N))//4,focused(B,G))
