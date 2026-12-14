"""Count only eligible arm positions and exclude every compulsory core term."""
from ebbwater import *
import highwater
@cache
def arm_candidates(d,l,i,j):
    # Positions relative to the first of the l-term core.
    m=7-l
    vals={-r*d for r in range(1,m+1)}|{(l-1+r)*d for r in range(1,m+1)}
    if m>=j-i and d%2==0:
        vals.update(r*d+d//2 for r in range(i,j))
        if m>j-i:
            vals.update((i*d-d//2,j*d+d//2))
    if m>=2*(j-i) and d%3==0:
        vals.update((i*d+d//3,i*d+2*d//3))
    return tuple(vals)
@cache
def arm(n,a,s,d,l):
    # Terms from index i to j inclusive appear in this prescribed arm [-a+1,0].
    i=max(0,(d-a-s)//d)
    j=min(l-1,(-s)//d)
    if i>=j:return n-l
    return n-l-a+(j-i+1)+sum(1-a<=s+v<=0 for v in arm_candidates(d,l,i,j))
@lru_cache(25000)
def refined(n,a,t,q):
    if q>=min(a,t):return n
    B=n+1-t;E=n+1-a
    def price(s,d,l):
        return min(arm(n,a,s,d,l),arm(n,t,-s-(l-1)*d,d,l))
    def labels(s,d):
        if s<1-B or s+5*d>E-1 or 5*d>=n:return 1
        if not hit(s,d,6,q):return 2*q+1
        return max(1,price(s,d,6))
    top=max(16,2*q+1)
    for d in range(1,(n-1)//4+1):
        for s in range(1-B,E-4*d):
            left=labels(s-d,d)
            right=labels(s,d)
            top=max(top,1+right)
            if 6*d>=n:left,right=1,max(left,right)
            m=(n-7+left+right)//2
            if m<=top or not hit(s-d,d,7,q):continue
            avail=price(s,d,5)
            top=max(top,min(avail,(avail+left+right-2)//2))
    return top
highwater.bounds6=refined
@lru_cache(30000)
def between(a,t,u,v,z):
    x,y=sorted((a+min(u,0),t-max(v,0)))
    if x<=0 or x*y<=z:return 10**6
    return z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z))
@lru_cache(30000)
def fair(a,t,r,s,z,e):
    # Empty rectangle of r by s central cells.
    if not r or not s or r*s<=e:return 10**6
    if sum(max(0,min(s,t-z//(a-i)))for i in range(r))>e:
        return r+s-1
    return 10**6
@lru_cache(60000)
def reach_pair(a,t,r,s,z,e):
    total=0
    for i in range(r):
        total+=max(0,min(s,t-z//(a-i)))
        if total>e:return i+1
    return 10**6
def injected(n,s,d,a,t,z,e,pos,other):
    Y=tuple(s+i*d for i in range(5))+(other,)
    r=min([a]+[-x for x in Y if x<=0])
    h=min([t]+[x for x in Y if x>=0])
    left=arm(n,a,pos,d,6)+reach_pair(a,t,r,h,z,e)
    right=arm(n,t,-pos-5*d,d,6)+reach_pair(t,a,h,r,z,e)
    return min(left,right)
@lru_cache(9000)
def precise(n,a,t,q,z,e):
    B=n+1-t;E=n+1-a;o=n+1-a-t
    def charges(s,d,l,m):
        Y=tuple(s+i*d for i in range(l))
        for x in Y[:-1]:
            m=min(m,o+between(a,t,x,x+d,z)+(3 if l==6 else 9))
        if l==6:
            r=min([a]+[-x for x in Y if x<=0])
            h=min([t]+[x for x in Y if x>=0])
            m=min(m,fair(a,t,r,h,z,e))
        return m
    top=max(16,2*q+2)
    for d in range(1,(n-1)//4+1):
        left=[1]*d
        for s in range(1-B,E-4*d):
            v=1
            if s+5*d<E and 5*d<n:
                v=2*q+1 if not hit(s,d,6,q) else min(arm(n,a,s,d,6),arm(n,t,-s-5*d,d,6))
                if v>=2:v=charges(s,d,6,v)
                v=max(1,v)
            top=max(top,1+v)
            u=left[s%d];left[s%d]=v
            total=u+v if 6*d<n else 1+max(u,v)
            if (n-7+total)//2<=top or not hit(s-d,d,7,q):continue
            avail=min(arm(n,a,s,d,5),arm(n,t,-s-4*d,d,5))
            if avail-1<=top or (avail+total-2)//2<=top:continue
            avail=charges(s,d,5,avail)
            m=max(0,min(avail-1,(avail+total-2)//2))
            if m<=top:continue
            only1=min((avail-1+u)//2,injected(n,s,d,a,t,z,e,s-d,s))if u>1 else 0
            only2=min((avail-1+v)//2,injected(n,s,d,a,t,z,e,s,s))if v>1 else 0
            both=min(injected(n,s,d,a,t,z,e,s,s-d),injected(n,s,d,a,t,z,e,s-d,s+5*d))if u>1 and v>1 and 6*d<n else 0
            top=max(top,min(m,max(avail//2,only1,only2,both)))
    return top
oldlimited=walnut.short_limit
def price_again(B,X):
    v=oldlimited(B,X)
    if B.K==B.H==8 and X.mid<min(X.A,X.T) and v>=45 and X.B.N-X.G.hi+1==X.A+X.T:
        return min(v,precise(B.N,X.A,X.T,X.mid,12*((X.G.hz+11)//12),4*((X.G.he+3)//4)))
    return v
walnut.short_limit=price_again
