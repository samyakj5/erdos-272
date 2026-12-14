"""Clipped square costs with central partners paid before all other hits."""
from functools import cache, lru_cache
from math import gcd,isqrt
from itertools import accumulate
from collections import Counter
INF=10**9
@cache
def omega(g):
    if g<=1:return 0
    p=next(x for x in range(2,g+1)if g%x==0)
    return 1+omega(g//p)
@cache
def extras(g):
    assert 1<=g<=96
    room=96
    if g==1:return (0,)*(room+1)
    w=max(Counter(omega(d)for d in range(1,g+1)if g%d==0).values())-1
    if w==0:return (0,)*(room+1)
    e=[w if i==0 else extras_one(gcd(g,i)) for i in range(g)]
    u=[0,*accumulate((e*((room+g)//g+1))[:room+g])]
    side=[max(u[i+j]-u[i]for i in range(g))for j in range(room+1)]
    return tuple(max(side[i]+side[j-i]for i in range(j+1))for j in range(room+1))
@cache
def extras_one(g):
    return max(Counter(omega(d)for d in range(1,g+1)if g%d==0).values())-1
@cache
def profile(F):
    assert 6<=len(F)<=9
    return tuple(tuple(max(f-j*u for j,f in enumerate(F[:len(F)-skip])) for u in range(9)) for skip in range(3))
def ceilroot(n):return isqrt(n-1)+1

def rootcost(F,o,z,e,A,Q,U,r,s,H):
    m=r+s
    f0,f1,f2=profile(F)
    # An assigned root is taken after exactly u earlier strip positions.
    def outside(i):
        d=A-i
        assert i<Q
        if d*d<=z:return min(96,o+(z-U)//(Q-i))
        return min(96,o+min((z-U)//(Q-i),2*d-ceilroot(4*(d*d-z))))
    v0=outside(m)
    xstrip=[0]
    for g in range(1,m+1):xstrip.append(max(xstrip[-1],v0+extras(g)[v0]))
    total=0
    # Retain both possible partners if the chosen avoider misses the strips.
    if H:
        a=min(Q-1-r,H);b=min(Q-1-s,H)
        v=[outside(i)for i in range(max(r+a,s+b)+1)]
    for u in range(m+1):
        # If an earlier strip position is hit, it is already excluded.
        pay=f1[u] if u else 0
        if u<m:pay=max(pay,f1[u+1]+xstrip[m-u])
        if H:
            # Left and right candidate inequalities are monotone in pair price.
            right=[0]
            for j in range(1,b+1):
                t=v[max(abs(r-u),s+j)]
                right.append(max(right[-1],t+extras(m-u+j)[t]))
            for i in range(1,a+1):
                t=v[max(abs(r-u),r+i)]
                x=t+extras(u+i)[t]
                y=right[min(b,H//i)]
                pay=max(pay,min(f1[u+1]+min(x,y),f2[u+2]+x+y))
        total+=min(pay,f0[u])
    return total
@lru_cache(200000)
def price(F,o,z,e,A,T,L=0,short=0):
    """All inherited geometric bounds with lower arms A,T."""
    assert A<=T
    if A>48 or o>96:return INF
    q=A-isqrt(z)
    if q<=1 or q*q<=e:return INF
    roots=[max(F)]
    for m in range(1,q):
        if m*q-m*m//4>e:break
        if m>=q-1 or m>6:return INF
        roots.append(roots[-1]+max(v-j*m for j,v in enumerate(F)))
    best=0
    for Q in range(q,A+1):
        U=(A-Q)*(T-Q)
        if U>z:continue
        for m,hit in enumerate(roots):
            H=e-m*Q+m*m//4
            if H<0:break
            if q>=L-1 and m<L-1 and H+short<(L-m)*(L-1-m)//2:continue
            if hit+H*o+H*(z-U)//(Q-1-m)<=best:continue
            for r in range(m//2+1):
                s=m-r
                extra=e-m*Q+r*s
                if extra<0:continue
                b=Q-1-s
                base=extra*o+extra*(z-U)//b
                if base+hit<=best:continue
                roots_now=rootcost(F,o,z,e,A,Q,U,r,s,extra)
                best=max(best,base+roots_now)
    return best
