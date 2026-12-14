"""Add a regular deficit at lengths 12..21, lifted to the weighted estimates."""
from functools import cache,lru_cache
from math import isqrt, comb
from itertools import accumulate
from collections import Counter
from age import gridfee,m,bnd
from toll import pr,div,tolls

@cache
def lift():
    for v,c in ((99,80),(120,101)):
        assert v-21+2>=c
        for t in range(15,130):
            baseline=gridfee(t,v,12,12)
            for w in range(0,t+1):
                diff=sum(min(i,t-i+1)-max(0,min(i,w-i+1)) for i in range(12,min(t+1,22)))
                x=v*(m(t)-m(w))-comb(t,3)+comb(w,3)-comb(max(0,w-v),3)
                x+=sum((v-i+2)*min(i,w-i+1)for i in range(3,min(12,w+1)))
                assert x>=baseline+c*diff
    return True

@cache
def prime_count(g):
    return 1+prime_count(g//pr[g][0]) if g>1 else 0
@cache
def weight(g):
    h=max(Counter(prime_count(j)for j in (1,*div[g])).values())-1
    return max(0,h-sum(weight(d)for d in div[g]if d<g))
@cache
def excess(cap,radius):
    vals=[sum(weight(d)*((cap+2*d-2)//d)for d in div[g])for g in range(1,radius+1)]
    return tuple(accumulate([0]+sorted(vals*2,reverse=True)[:23]))
@lru_cache(50000)
def central(n,o,z,R):
    u=R+1
    assert u*u>z
    D=o+2*u-isqrt(4*(u*u-z))
    return tuple(i*D+t for i,t in enumerate(excess(D,n-1-2*R)))
@cache
def common(n,g):
    return g*(12*(2*n-2-g-12)//2+tolls(n,2)[12])

@lru_cache(50000)
def bank(n,l,u,H,j,b):
    total=0
    rec=[0]*n
    for d in range(2,(n-1)//14+1):
        a=l//d+1
        c=u//d+1
        v=bnd(n,d)
        values=[(i,max(0,min(i,v-i+1)-max(0,i-a)-max(0,i-c))) for i in range(12,min(j,v)+1)]
        pay=sum(t for i,t in values)
        if not pay:continue
        total+=pay
        for r in range(b-1,min(j,H//d+1)):
            rec[d*r]+=sum(min(t,max(0,i-r))for i,t in values)
    return total-max(rec)

@lru_cache(50000)
def tax(n,A,lo,hi,short,T):
    if A<=11*(n+1):return 0
    h=m(hi)-A
    z=h-short
    assert z>=0
    L=(lo+1-isqrt((hi+1)**2-4*(A+3))+1)//2
    M=(lo+2)//2
    if L<=1:return 0
    x=L-1-(h+3)//M
    y=M-1-(h+3)//L
    best=0
    for step in range(16):
        R=isqrt(z)+step
        if R>=L or 2*R+24>lo:break
        cost=central(n,n-lo,z,R)
        for j in range(12,22):
            b=0
            while b<=12 and common(n,b)+(j-b)*cost[j-b]<T:b+=1
            if b<2:break
            best=max(best,bank(n,x-R,y-R,hi-1-2*R,j,b))
    return best
