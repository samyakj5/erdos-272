"""Three-unit count with exact terminal widths and protected slots."""
from math import comb
from functools import lru_cache
from slots87 import counts
from guard89 import save as protected
from guard100 import options,duplicate

@lru_cache(60000)
def save(n,L,A,T,r,s,Q,X,Y):
    if not r+s:return 0
    o=n+1-A-T
    bound=10**6
    for left in range(o+1):
        p=left+A-1
        x=left+Y;y=o-left+X
        a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
        first=p-r;last=p+s
        # Only use one mark per interval per root.
        P=options(n,L,first,last,x,y,a,b,left,o-left,2)
        Z=options(n,L,first,last,x,y,a,b,left,o-left,3)
        for mask,u,u2 in P:
            for alt,v,v2 in Z:
                c=min(3,mask.bit_count());e=min(3,alt.bit_count())
                pay=max(c*u,e*v)
                overlap=max(0,c+e-(mask|alt).bit_count())
                if overlap:
                    index=((mask&alt)&-(mask&alt)).bit_length()-1
                    assert index>=0
                    cross,_=duplicate(n,first,last,x,y,a,b,left,o-left,index)
                    pay=max(pay,c*u+e*v-overlap*cross)
                else:pay=c*u+e*v
                bound=min(bound,pay)
    return max(bound,protected(n,L,A,T,r,s,Q,X,Y))

@lru_cache(30000)
def counts5(n,A,T,i,z,u):
    o=n+1-A-T
    lo=A-i-1;hi=T+i-1
    best=0
    for ell in range(o+1):
        left=lo+ell;right=hi+o-ell
        charge=(left//4-lo//4+2*(left//6-lo//6)
              +right//4-(hi-u)//4+2*(right//6-(hi-u)//6))
        def aboard(y):return -left<=y<=right
        for d in range(-(left//2),right//2+1):
            if not d or not aboard(-2*d):continue
            for t in (2,3):
                if t==2:
                    if not (aboard(3*d)or aboard(-4*d)):continue
                elif not (aboard(-3*d)and aboard(3*d)):continue
                x,y=sorted((d,-t*d))
                if x< -lo or y>hi-u or (y>i and (A-i+x)*(T+i-u-y)<=z-(A-i)*u):charge+=1
        best=max(best,charge)
    return best

@lru_cache(70000)
def bill(n,L,A,T,z,r,s,Q,p,q):
    assert L>=5
    o=n+1-A-T
    U=(A-Q)*(T-Q)if Q else 0
    if min(A-r,T-s)**2<=z:return (10**9,10**9)
    def limit(a,i):
        if not i:return 0
        b=A+T-a
        return min(z//(a-i),(z-U)//(Q-i),b-Q)if Q else z//(a-i)
    def slot(a,b,i,x,used):
        u=o+x
        w=u*(n-2-used)-comb(u,2)+z-(a-i)*x
        return (w+counts5(n,a,b,i,z,x))*q-3*p*x
    piv=slot(A,T,0,0,0)
    wet=dry=0
    def side(a,b,k,t,d,X):
        opt=[[-10**9]*(X*k+1)for _ in range(X+1)]
        opt[0][0]=0
        for i in range(1,k+1):
            tab=[[-10**9]*(X*k+1)for _ in range(X+1)]
            buf=[-10**9]*(X*k+1)
            for u in range(min(X,limit(a,i))+1):
                pay=slot(a,b,i,u,i+min(i-1+d,t))-q*(k-i+max(0,t-i+1-d))*u
                for x in range((i-1)*X+1):
                    buf[x]=max(buf[x],opt[u][x])
                    if buf[x]>-10**8:tab[u][x+u]=buf[x]+pay
            opt=tab
        return tuple(opt[X])
    low=[side(A,T,r,s,0,x)for x in range(limit(A,r)+1)]
    high=[side(T,A,s,r,1,y)for y in range(limit(T,s)+1)]
    for X,a in enumerate(low):
        for Y,b in enumerate(high):
            cap=z-X*(A-1-r)-Y*(T-1-s)+X*Y
            if Q:cap=min(cap,z-U-X*(Q-1-r)-Y*(Q-1-s))
            if cap<X+Y:continue
            best=max((v+max(b[:cap-u+1])for u,v in enumerate(a)if v>-10**8 and u<=cap),default=-10**9)
            if best< -10**8:continue
            fee=save(n,L,A,T,r,s,Q,X,Y)
            wet=max(wet,piv+best-q*fee)
            dry=max(dry,piv+best)
    return 2*wet//3,2*dry//3
