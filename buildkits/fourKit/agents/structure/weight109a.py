from match109 import score
"""Pay four units at each root using interior, tail and cross pair supplies."""
from functools import lru_cache
from math import comb
from petals82 import layer
from weight104b import short

def scopes(n,A,T,z,r,s,ell):
    # Interior indexed [0,w). The exterior consists of positions [-ell,0),[w,n-ell).
    w=A+T-1;o=n-w;p=A-1
    ext=(*range(-ell,0),*range(w,n-ell))
    roots=[p]
    for i in range(1,max(r,s)+1):
        if i<=r:roots.append(p-i)
        if i<=s:roots.append(p+i)
    def point(x):return 1<<(ell+x)
    inside=(1<<w)-1
    inside<<=ell
    options=[]
    price=0
    for z0,c in enumerate(roots):
        v=w-1-z0
        L=[]
        for k,y in enumerate(ext):
            price+=layer(w,c,y-c,4)
            cap=(score(c,w-c-1,tuple(x-c for x in roots[:z0]),y-c)+1)//2
            L.append((point(y),(k,),2,min(cap,v//2)))
            other=2*c-y
            if other in ext and y<other:L.append((point(y)|point(other),(k,ext.index(other)),1,v))
            for b in (other,(c+y)//2 if (c+y)%2==0 else -1):
                if not (0<=b<w) or b in roots[:z0]:continue
                # A crooked three-term interior trace, spanning y with b.
                if b<p:u=min(w-1-p,z//(b+1))
                elif b>p:u=min(p,z//(w-b))
                else:continue
                if u:L.append((point(y)|point(b),(k,),1,u))
        options.append(L)
    pack=tuple((0,o,w-1-i,inside,tuple(L))for i,L in enumerate(options))
    return short(pack)+price
@lru_cache(50000)
def total(n,A,T,z,r,s):
    """Four-unit price before the disjoint grid deduction."""
    w=A+T-1;o=n-w;p=A-1
    M=1+r+s
    d=min(A-r,T-s)
    if not 1<=o<=6 or M>6 or d<=2*M or 2*d<=max(A-1+s,T-1+r)+o or 2*o>=d:return 10**6
    Z=2*M*z
    slots=o*(M*(w-1)-comb(M,2))
    ext=3*M*comb(o,2)
    rare=0
    for c in range(p-r,p+s+1):
        for i in range(-n//4,n//4+1):
            if not i:continue
            if c-2*abs(i)<-o or c+2*abs(i)>=w+o:continue
            x,y=sorted((c+i,c-2*i))
            if 0<=x<p<y<w and (x+1)*(w-y)<=z:rare+=2
    supplement=max(scopes(n,A,T,z,r,s,ell)for ell in range(o+1))
    return Z+slots+ext+rare+supplement
@lru_cache(100000)
def bill(n,L,A,T,z,r,s,Q,p,q):
    from guard89 import save
    from petals82 import root_limit
    U=(A-Q)*(T-Q) if Q else 0
    m=r+s
    if m>5 or n+1-A-T>6 or min(A-r,T-s)**2<=z:return 10**9
    def limit(a,k):
        if not k:return 0
        return min(z//(a-k),(z-U)//(Q-k)if Q else z)
    best=0
    for x in range(limit(A,r)+1):
        Y=min(limit(T,s),(z-x*(A-r))//(T-s-x))
        if Q:Y=min(Y,(z-U-x*(Q-r))//(Q-s))
        for y in range(Y+1):
            rem=z-x*(A-r)-y*(T-s)+x*y
            if rem<0:continue
            old=2*q*root_limit(n,A-y,T-x,rem,r,s,True)
            w=total(n,A-y,T-x,rem,r,s)
            pay=save(n,L,A,T,r,s,Q,x,y)
            best=max(best,min(old,q*(w-pay)//2)-2*p*(x+y))
    return best
