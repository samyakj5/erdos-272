from functools import lru_cache
from guard89 import options,duplicate
@lru_cache(100000)
def saveat(n,L,A,T,r,s,Q,X,Y,left):
    o=n+1-A-T
    p=left+A-1
    x=left+Y;y=o-left+X
    a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
    first=p-r;last=p+s
    P=options(n,L,first,last,x,y,a,b,left,o-left,2)
    Z=options(n,L,first,last,x,y,a,b,left,o-left,3)
    bound=10**6
    for mask,u,u2 in P:
        for alt,v,v2 in Z:
            c=min(2,mask.bit_count());e=min(2,alt.bit_count())
            pay=max(c*u2,e*v2)
            overlap=max(0,c+e-(mask|alt).bit_count())
            loss=0
            if overlap:
                index=((mask&alt)&-(mask&alt)).bit_length()-1
                assert index>=0
                cross,more=duplicate(n,first,last,x,y,a,b,left,o-left,index)
                loss=overlap*(cross+more)
            pay=max(pay,c*u2+e*v2-loss)
            bound=min(bound,pay)
    return bound
@lru_cache(100000)
def save(n,L,A,T,r,s,Q,X,Y):
    return min(saveat(n,L,A,T,r,s,Q,X,Y,l)for l in range(n+2-A-T))
