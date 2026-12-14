"""Discard high uncovered degree endpoints. The remaining irregular sets pivot at a unique central position."""
from math import isqrt,comb
from functools import lru_cache
def ceiling(v):
 return isqrt(v-1)+1 if v else 0
def strip(n,q,l):
 return sum(b*(n-2-j)-comb(b,2) for j in range(q) for b in [min(l,max(0,n-1-j))])
def rooted(n,k,h,r,misc,off):
 if not r:return misc
 if h==k:return strip(n,r,k)+misc
 return max(strip(n,r,k)+misc,
            h*(n-2)-comb(h,2)+min(off,strip(n-1,r-1,k-1)+misc))
@lru_cache(100000)
def peel(n,k,h,L,o,z,e,a,off=10**6):
 best=10**10
 for Q in range(isqrt(e)+1,a-isqrt(z)+1):
    d=a-Q+1
    assert Q*Q>e and d*d>z
    m=2*Q-ceiling(4*(Q*Q-e))
    b=min(m,Q-1)
    high=2*d-ceiling(4*(d*d-z))
    worst=0
    for r in range(high+1):
        zz=z-r*d+r*r//4
        assert zz>=0
        s=max(1,a-b-r)
        # q is anchored, at least one arm has two or more terms if L>=4
        need=L//2
        depth=s-(s-1)//need
        if L>=5 and (s-(s-1)//2)**2>zz:depth=s-(s-1)//(L-2)
        x=max(0,zz-depth+1)
        misc=(m+1)*x
        worst=max(worst,rooted(n,k,h,o+r,misc,off))
        if worst>=best:break
    best=min(best,worst)
 return best

@lru_cache(200000)
def rare(n,L,d,z):
 if L<4:return 10**6
 if L>=7:return 0
 N=n-1
 if L>=5:return N//6
 a=2*sum(1 for i in range(1,N//4+1) if max(0,d-2*i)*max(0,d-i)<=z)
 b=sum(max(0,(n-d)//j-max(0,(d-isqrt(z)-1)//j))for j in [4,6])
 return a+min(N//4,2*b)
def capacity(n,L,d,o,z):
 u=z//d;w=min(o+u,n-1)
 v=w*(n-2)-comb(w,2)
 rest=z-u*d
 # max over possible u, increments n-2-o-u-d might become negative
 if w+d>n-1:return 10**9
 return min(v+rest,(v+rest+rare(n,L,d,z))//2)
@lru_cache(180000)
def sail(n,L,o,z,e,a):
 best=10**8
 for Q in range(a-isqrt(z),isqrt(e),-1):
    D=a-Q+1
    u=2*D-ceiling(4*(D*D-z))
    worst=0
    for m in range(2*Q-ceiling(4*(Q*Q-e))+1):
        holes=e-m*Q+m*m//4
        d=a-min(m,Q-1)
        root=capacity(n,L,d,o,z)
        val=(m+1)*root+(o+u)*holes
        worst=max(worst,val)
        if worst>=best:break
    best=min(best,worst)
 return best

