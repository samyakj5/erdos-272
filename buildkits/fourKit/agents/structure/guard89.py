"""Protected pairs at the ordinary arms, plus same-side pairs at an exterior endpoint."""
from functools import lru_cache
from cloud56 import cap,pen
from guard86 import pairs
@lru_cache(160000)
def cost(v,M,L,l,r,x,y,a,b,f,g):
    if v<L:return 0,0
    base=cap(M,L)-cap(v,L)
    one=double=10**6
    for i,h in enumerate(pen(v,L),1):
        if h>=one and 2*h>=double:continue
        ll=min(l,i);rr=min(r,v+1-i)
        xx=min(x,ll);yy=min(y,rr)
        aa=min(a,ll);bb=min(b,rr)
        q=pairs(v,L,xx,rr)+pairs(v,L,ll,yy)-pairs(v,L,xx,yy)
        if aa>xx and bb>yy:
            q+=pairs(v,L,aa,bb)-pairs(v,L,xx,bb)-pairs(v,L,aa,yy)+pairs(v,L,xx,yy)
        # For each of the g right exterior endpoints mark at most r-g intervals.
        # For each of the f left exterior endpoints mark at most l-f further intervals.
        u=min(ll,r-g);w=min(rr,l-f)
        extra=pairs(v,L,u,min(g,rr))+pairs(v,L,min(f,ll),w)-pairs(v,L,min(f,u),min(g,w))
        one=min(one,h+q)
        double=min(double,2*h+q+extra)
    return base+one,2*base+double
@lru_cache(160000)
def options(n,L,first,last,x,y,a,b,extL,extR,d):
    arr=[]
    M=(n-1)//d+1
    for h in range(d):
        def left(t):return max(0,(t+d-1-h)//d)
        v=left(n)
        l=left(first);r=v-left(last+1)
        t=v-l-r
        if not t:return ((0,0,0),)
        mask=sum(1<<(i-first)for i in range(first,last+1)if i%d==h)
        xx=min(l,left(x));yy=min(r,v-left(n-y))
        aa=min(l,left(a));bb=min(r,v-left(n-b))
        f=min(l,left(extL));g=min(r,v-left(n-extR))
        one,double=cost(v,M,L,l,r,xx,yy,aa,bb,f,g)
        arr.append((mask,one,double))
    return tuple(arr)
@lru_cache(100000)
def duplicate(n,first,last,x,y,a,b,extL,extR,index):
    d=6;h=(first+index)%d
    def left(t):return max(0,(t+d-1-h)//d)
    v=left(n)
    l=left(first);r=v-left(last+1)
    xx=min(l,left(x));yy=min(r,v-left(n-y))
    aa=min(l,left(a));bb=min(r,v-left(n-b))
    f=min(l,left(extL));g=min(r,v-left(n-extR))
    cross=l*yy+r*xx-xx*yy+max(0,aa-xx)*max(0,bb-yy)
    more=(2*l-1-f)*f//2+(2*r-1-g)*g//2
    return cross,more
@lru_cache(100000)
def save(n,L,A,T,r,s,Q,X,Y):
    if r+s==0:return 0
    o=n+1-A-T
    bound=10**6
    for left in range(o+1):
        p=left+A-1
        x=left+Y;y=o-left+X
        a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
        first=p-r;last=p+s
        P=options(n,L,first,last,x,y,a,b,left,o-left,2)
        Z=options(n,L,first,last,x,y,a,b,left,o-left,3)
        for mask,u,u2 in P:
            for alt,v,v2 in Z:
                pay=max(u2,v2,2*u if mask.bit_count()>=2 else 0,2*v if alt.bit_count()>=2 else 0)
                for c in range(1,min(2,mask.bit_count())+1):
                    for e in range(1,min(2,alt.bit_count())+1):
                        overlap=max(0,c+e-(mask|alt).bit_count())
                        loss=0
                        if overlap:
                            index=((mask&alt)&-(mask&alt)).bit_length()-1
                            assert index>=0
                            cross,more=duplicate(n,first,last,x,y,a,b,left,o-left,index)
                            loss=overlap*(cross+(more if c==e==1 else 0))
                        pay=max(pay,(u2 if c==1 else 2*u)+(v2 if e==1 else 2*v)-loss)
                bound=min(bound,pay)
    return bound
