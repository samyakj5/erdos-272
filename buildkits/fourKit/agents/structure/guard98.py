"""Four-unit root weights, charging at most four units to an absent regular."""
from functools import lru_cache
from cloud56 import cap,pen
from guard86 import pairs

@lru_cache(100000)
def cost(v,M,L,l,r,x,y,a,b,f,g):
    if v<L:return 0
    base=4*(cap(M,L)-cap(v,L))
    best=10**6
    for i,h in enumerate(pen(v,L),1):
        if 4*h>=best:continue
        ll=min(l,i);rr=min(r,v+1-i)
        xx=min(x,ll);yy=min(y,rr);aa=min(a,ll);bb=min(b,rr)
        q=pairs(v,L,xx,rr)+pairs(v,L,ll,yy)-pairs(v,L,xx,yy)
        if aa>xx and bb>yy:
            q+=pairs(v,L,aa,bb)-pairs(v,L,xx,bb)-pairs(v,L,aa,yy)+pairs(v,L,xx,yy)
        F=min(ll,f);G=min(rr,g)
        crossed=pairs(v,L,F,rr)+pairs(v,L,ll,G)-pairs(v,L,F,G)
        both=pairs(v,L,F,G)
        u=min(ll,r-g);w=min(rr,l-f)
        extra=pairs(v,L,u,G)+pairs(v,L,F,w)-pairs(v,L,min(f,u),min(g,w))
        best=min(best,4*h+2*q-crossed+2*both+extra)
    return base+best

@lru_cache(100000)
def opt(n,L,first,last,x,y,a,b,c,extL,extR,d):
    h=c%d
    def left(t):return max(0,(t+d-1-h)//d)
    v=left(n)
    l=left(first);r=v-left(last+1)
    xx=min(l,left(x));yy=min(r,v-left(n-y))
    aa=min(l,left(a));bb=min(r,v-left(n-b))
    f=min(l,left(extL));g=min(r,v-left(n-extR))
    return cost(v,(n-1)//d+1,L,l,r,xx,yy,aa,bb,f,g)
@lru_cache(100000)
def single(n,L,A,T,r,s,Q,left,right,ell):
    o=n+1-A-T;p=ell+A-1
    X=left[-1]if r else 0;Y=right[-1]if s else 0
    x=ell+Y;y=o-ell+X
    a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
    best=0
    for d in range(2,min(5,r+s+1)+1):
        fees=[0]*d
        for k in range(-r,s+1):
            l=ell+(right[k-1]if k>0 else 0)
            u=o-ell+(left[-k-1]if k<0 else 0)
            fees[k%d]=max(fees[k%d],opt(n,L,p-r,p+s,x,y,a,b,p+k,l,u,d))
        best=max(best,min(fees))
    return best
