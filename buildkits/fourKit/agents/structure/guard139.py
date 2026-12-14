"""Single crossing-pair guard with an optional ban on all central step-two APs."""
from functools import lru_cache
from guard89 import duplicate,options
from guard86 import pairs
from cloud56 import cap,pen

@lru_cache(120000)
def off(n,L,first,last,x,y,a,b,diff):
    D=[]
    M=(n+1)//2
    for h in (0,1):
        def left(t):return max(0,(t+1-h)//2)
        v=left(n);l=left(first);r=v-left(last+1)
        mask=sum(1<<(i-first)for i in range(first,last+1)if i%2==h)
        xx=min(l,left(x));yy=min(r,v-left(n-y))
        aa=min(l,left(a));bb=min(r,v-left(n-b))
        assert xx<=aa and yy<=bb and aa+bb<=v
        skip=left(a+diff);central=left(n-b-diff)-skip
        score=10**6
        for t,f in enumerate(pen(v,L)):
            if skip<=t<skip+central:
                f+=cap(central,L)-pen(central,L)[t-skip]
            ll=min(l,t+1);rr=min(r,v-t)
            X=min(xx,ll);Y=min(yy,rr)
            A=min(aa,ll);B=min(bb,rr)
            m=pairs(v,L,X,rr)+pairs(v,L,ll,Y)-pairs(v,L,X,Y)
            m+=pairs(v,L,A,B)-pairs(v,L,X,B)-pairs(v,L,A,Y)+pairs(v,L,X,Y)
            score=min(score,f+m)
        D.append((mask,cap(M,L)-cap(v,L)+score,0))
    return D
@lru_cache(100000)
def joint(n,L,A,T,r,s,Q,X,Y,mode,R):
    o=n+1-A-T
    bound=10**6
    for left in range(o+1):
        p=left+A-1
        x=left+Y;y=o-left+X
        a=p-Q+1;b=n-p-Q
        first=p-r;last=p+s
        P=(off(n,L,first,last,x,y,a,b,Q-R)if mode<0 else options(n,L,first,last,x,y,a,b,left,o-left,2))
        Z=options(n,L,first,last,x,y,a,b,left,o-left,3)
        for mask,u,_ in P:
            if mode>=0 and mask and not any((r-i)%2==mode for i in range(r+s+1)if mask>>i&1):continue
            for alt,v,_ in Z:
                if mode>=0:alt&=mask
                c=min(4,mask.bit_count());e=min(4,alt.bit_count())
                overlap=max(0,c+e-(mask|alt).bit_count())
                pay=max(c*u,e*v)
                if overlap:
                    index=((mask&alt)&-(mask&alt)).bit_length()-1
                    cross,_=duplicate(n,first,last,x,y,a,b,left,o-left,index)
                    pay=max(pay,c*u+e*v-overlap*cross)
                else:pay=c*u+e*v
                bound=min(bound,pay)
    return bound
