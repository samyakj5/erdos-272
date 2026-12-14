from functools import lru_cache
from guard100 import options,duplicate,cost
@lru_cache(120000)
def improve(n,L,first,last,x,y,a,b,d):
    # For a single root, minimize its double count over all effective tails,
    # each contained in the extended tails. Use guards with no shared root.
    arr={}
    for h in range(d):
        def left(t):return max(0,(t+d-1-h)//d)
        v=left(n);M=(n+d-1)//d
        l=left(first);r=v-left(last+1)
        t=v-l-r
        if not t:return {0:0}
        mask=sum(1<<(i-first)for i in range(first,last+1)if i%d==h)
        xx=min(l,left(x));yy=min(r,v-left(n-y))
        aa=min(l,left(a));bb=min(r,v-left(n-b))
        aa=max(aa,xx);bb=max(bb,yy)
        # Uniformly eligible endpoint pairs with an extended tail or a
        # forced corner. All extended tails are eligible whether or not
        # the current root regards them as exterior.
        arr[mask]=min(rate(v,M,L,l,r,xx,yy,aa,bb,f,g) for f in range(xx+1)for g in range(yy+1))
    return arr
from cloud56 import cap,pen
from guard86 import pairs
@lru_cache(150000)
def rate(v,M,L,l,r,x,y,a,b,f,g):
    if v<L:return 0
    best=10**6
    for i,h in enumerate(pen(v,L),1):
        if 2*h>=best:continue
        ll=min(l,i);rr=min(r,v+1-i)
        xx=min(x,ll);yy=min(y,rr);aa=min(a,ll);bb=min(b,rr)
        q=pairs(v,L,xx,rr)+pairs(v,L,ll,yy)-pairs(v,L,xx,yy)
        if aa>xx and bb>yy:
            q+=pairs(v,L,aa,bb)-pairs(v,L,xx,bb)-pairs(v,L,aa,yy)+pairs(v,L,xx,yy)
        F=min(f,ll);G=min(g,rr)
        crossed=pairs(v,L,F,rr)+pairs(v,L,ll,G)-pairs(v,L,F,G)
        u=min(ll,r-g);w=min(rr,l-f)
        extra=pairs(v,L,u,G)+pairs(v,L,F,w)-pairs(v,L,min(f,u),min(g,w))
        best=min(best,2*h+2*q-crossed+extra)
    return 2*(cap(M,L)-cap(v,L))+best
@lru_cache(100000)
def saveat(n,L,A,T,r,s,Q,X,Y,left):
    o=n+1-A-T
    p=left+A-1
    x=left+Y;y=o-left+X
    a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
    first=p-r;last=p+s
    P=options(n,L,first,last,x,y,a,b,left,o-left,2)
    Z=options(n,L,first,last,x,y,a,b,left,o-left,3)
    I=improve(n,L,first,last,x,y,a,b,2)
    J=improve(n,L,first,last,x,y,a,b,3)
    bound=10**6
    for mask,u,u2 in P:
        for alt,v,v2 in Z:
            c=min(2,mask.bit_count());e=min(2,alt.bit_count())
            dc=max(0,I[mask]-u2);de=max(0,J[alt]-v2)
            pay=max(c*(u2+dc),e*(v2+de))
            overlap=max(0,c+e-(mask|alt).bit_count())
            loss=0
            if overlap:
                index=((mask&alt)&-(mask&alt)).bit_length()-1
                assert index>=0
                cross,more=duplicate(n,first,last,x,y,a,b,left,o-left,index)
                loss=overlap*(cross+more)
            pay=max(pay,c*u2+e*v2-loss+(c-overlap)*dc+(e-overlap)*de)
            bound=min(bound,pay)
    return bound
