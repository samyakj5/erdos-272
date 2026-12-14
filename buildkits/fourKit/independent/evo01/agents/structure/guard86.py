"""Simultaneous step-two and step-three deductions from private pairs."""
from functools import lru_cache
from cloud56 import cap, pen
def triangle(x):return x*(x+1)//2 if x>0 else 0
def pairs(v,L,l,r):
    d=l+r-v+L-2
    return l*r-triangle(d)+triangle(d-l)+triangle(d-r)-triangle(d-l-r)
@lru_cache(180000)
def cost(v,M,L,l,r,x,y,a,b):
    # l,r prefix/suffix lengths for candidate endpoints. Tails x,y and forced corner a,b.
    if v<L:return 0
    lo=10**6
    for i,f in enumerate(pen(v,L),1):
        if f>=lo:continue
        ll=min(l,i);rr=min(r,v+1-i)
        xx=min(x,ll);yy=min(y,rr)
        aa=min(a,ll);bb=min(b,rr)
        q=pairs(v,L,xx,rr)+pairs(v,L,ll,yy)-pairs(v,L,xx,yy)
        if aa>xx and bb>yy:
            q+=pairs(v,L,aa,bb)-pairs(v,L,xx,bb)-pairs(v,L,aa,yy)+pairs(v,L,xx,yy)
        lo=min(lo,f+q)
    return cap(M,L)-cap(v,L)+lo
@lru_cache(120000)
def options(n,L,first,last,x,y,a,b,d):
    # Coordinates 0..n-1. x,y count exterior+terminal positions, a,b widths at corner.
    arr=[]
    M=(n-1)//d+1
    for h in range(d):
        def left(t):return max(0,(t+d-1-h)//d)
        v=left(n)
        l=left(first);r=v-left(last+1)
        t=v-l-r
        if not t:return ((0,0),)
        mask=sum(1<<(i-first)for i in range(first,last+1)if i%d==h)
        xx=min(l,left(x));yy=min(r,v-left(n-y))
        aa=min(l,left(a));bb=min(r,v-left(n-b))
        fee=cost(v,M,L,l,r,xx,yy,aa,bb)
        arr.append((mask,fee))
    return tuple(arr)
@lru_cache(60000)
def save(n,L,A,T,r,s,Q,X,Y):
    if r+s==0:return 0
    o=n+1-A-T
    bound=10**6
    for left in range(o+1):
        p=left+A-1
        x=left+Y;y=o-left+X
        a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
        first=p-r;last=p+s
        P=options(n,L,first,last,x,y,a,b,2)
        Z=options(n,L,first,last,x,y,a,b,3)
        for mask,u in P:
            for alt,v in Z:
                m=min(2,mask.bit_count());h=min(2,alt.bit_count())
                overlap=max(0,m+h-(mask|alt).bit_count())
                bound=min(bound,m*u+h*v-overlap*min(u,v))
    return bound
