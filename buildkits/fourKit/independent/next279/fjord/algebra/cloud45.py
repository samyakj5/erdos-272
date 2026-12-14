"""Ordinary interval square cut off by the first uncovered diagonal entry."""
from peel28 import isqrt,comb,ceiling,lru_cache

@lru_cache(90000)
def few(n,L,A,T,i,z,x):
    # root q=p-i, x uncovered vertices from its right. The o exterior positions are counted separately.
    if L<4:return 10**8
    if L>=7:return 0
    u=A-i;v=T+i
    o=n+1-A-T
    rem=z-u*x
    val=0
    if L==4:
        for d in range(1,(min(u+o,v+o,(n+1)//2)-1)//2+1):
            val+=u<=2*d or v<=d or (d>i and (u-2*d)*max(0,v-d-x)<=rem)
            val+=v<=2*d or u<=d or (2*d>i and (u-d)*max(0,v-2*d-x)<=rem)
    for t in ([4,6]if L==4 else [6]):
        val+=(v+o-1)//t-(v-1-x)//t+(u+o-1)//t-(u-1)//t
    return val

@lru_cache(360000)
def fee(n,L,A,T,i,z,x,used):
    o=n+1-A-T
    free=(o+x)*(n-2-used)-comb(o+x,2)+z-x*(A-i)
    return min(free,(free+few(n,L,A,T,i,z,x))//2)
@lru_cache(300000)
def priced(n,L,A,T,z,r,s,p,q,Q):
    corner=(A-Q)*(T-Q) if Q else 0
    # maximize q times the root price minus p times the already charged strip edges.
    if min(A-r,T-s)**2<=z:return 10**12
    def cost(a,b,k,j,opp,l):
        v=0
        for i in range(1,k+1):
            d=a-i
            x=min(j,z//d)
            if Q:x=min(x,(z-corner)//(Q-i))
            v+=max(q*fee(n,L,a,b,i,z,w,i+min(opp,i-1+l))-p*w for w in range(x+1))
        return v
    base=q*fee(n,L,A,T,0,z,0,0)
    if not r:return base+cost(T,A,s,z//(T-s),0,0)
    return base+max(cost(A,T,r,x,s,0)+cost(T,A,s,(z-(A-r)*x)//(T-s-x),r,1) for x in range(z//(A-r)+1))
@lru_cache(100000)
def rain(n,L,o,z,e,a):
 if o>25 or n+1-o<2*a or a-isqrt(z)<=isqrt(e):return 10**10
 best=0
 for Q in range(a-isqrt(z),a+1):
    R=a-Q
    corner=R*(n+1-o-a-Q)
    if corner>z:continue
    mmax=2*Q-ceiling(4*(Q*Q-e))
    if mmax>=Q-1 or mmax>12:return 10**10
    for m in range(mmax+1):
      for r in range(m//2+1):
        s=m-r
        H=e-m*Q+r*s
        if H<0:continue
        d=a-1-s
        if d*d<=z:return 10**10
        b=Q-1-s
        w=max((priced(n,L,A,T,z,r,s,H,b,Q if R else 0)+H*(z-U))//b
           for A in range(a,n+2-o-a)for T in [n+1-o-A]for U in [(A-Q)*(T-Q) if R else 0]if U<=z)
        best=max(best,w+H*o)
 return best
@lru_cache(200000)
def cross(n,L,o,z,e,a):
 best=rain(n,L,o,z,e,a)
 if o>25 or n+1-o<2*a or a-isqrt(z)<=isqrt(e):return best
 for Q in range(a-1,a-isqrt(z),-1):
    R=a-Q
    if R*(a*Q-e)<=z*Q:continue
    mmax=2*Q-ceiling(4*(Q*Q-e))
    if mmax>=Q-1 or mmax>12:continue
    local=0
    for m in range(mmax+1):
      for r in range(m//2+1):
        s=m-r
        H=e-m*Q+r*s
        if H<0:continue
        b=Q-1-s
        if (a-s)**2<=z:
            local=10**10; break
        w=max(priced(n,L,A,n+1-o-A,z,r,s,H,b,0) for A in range(a,n+2-o-a))
        v=max(z*H,2*z*H-ceiling(4*z*H*H*R*R))
        local=max(local,(w+v)//b+H*o)
        if local>=best:break
      if local>=best:break
    best=min(best,local)
 return best

