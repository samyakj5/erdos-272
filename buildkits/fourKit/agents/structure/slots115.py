"""A four-slot bound through selected roots, with at most four rich exceptions if k=h=4."""
from math import comb
from functools import lru_cache
from collections import Counter
from radial115 import profiles
import slots111,guard99

@lru_cache(20)
def sparse(n):
    rows=[(X,M) for X,M,y in profiles(n)[0]if y is None]
    count=Counter(p for X,M in rows for p in M)
    ans=[]
    for X,M in rows:
        key=max(M,key=lambda p:(count[p],p))
        pos=min([n]+[t for t in X if t>0])
        ans.append((-min(X),max(X),pos,tuple(tuple(sorted(p))for p in M),key,4-len(M)))
    return tuple(ans)

@lru_cache(70000)
def rare(n,A,T,i,z,u,used):
    o=n+1-A-T
    lo=A-i-1;hi=T+i-1-u
    spare=z-(A-i)*u
    marks={}
    for l,r,pos,miss,key,fee in sparse(n):
        if pos<=used or max(0,l-lo)+max(0,r-hi-u)>o or marks.get(key,0)>=fee:continue
        for a,b in miss:
            if a< -lo or b>hi:continue
            if not (a<0 and b>i and (lo+1+a)*(hi+1-b)<=spare):break
        else:marks[key]=fee
    return sum(marks.values())

@lru_cache(100000)
def rates(n,A,T,i,z,u,used,square):
    o=n+1-A-T
    lo=A-i-1;hi=T+i-1-u
    spare=z-(A-i)*u
    DL=(lo+o)//3;DR=(hi+u+o)//3
    if min(lo+1,hi+1)*2<=max(lo+o,hi+u+o)or max(DR-i,DL+i)>=square:
        # Ignore all rich and cheap caps in this case.
        return (10**8,)*3
    P=max(4,(n-2-used)//3)
    aL=lo+1-DL;aR=hi+1-DR
    bound=[0]*3
    for a in range(min(A-square,spare//aR)+1 if DR>used else 1):
        for b in range(min(T-u-square,spare//aL)+1):
            imp=spare+a*b-a*aR-b*aL
            if imp<0:continue
            for j,k in enumerate((0,1,4)):
                ext=4*(o+u)+min(o+u,k)*(P-4)
                inner=4*(a+b)+min(a+b,max(0,k-o-u))*(P-4)
                bound[j]=max(bound[j],ext+min(inner,imp+a+b))
    r=rare(n,A,T,i,z,u,used)
    w=(o+u)*(n-2-used)-comb(o+u,2)+spare
    return tuple(w+r+c for c in bound)

@lru_cache(60000)
def save(n,L,A,T,r,s,Q,X,Y):
    return max(slots111.save(n,L,A,T,r,s,Q,X,Y),guard99.save(n,L,A,T,r,s,Q,X,Y))

@lru_cache(35000)
def bill(n,L,A,T,z,r,s,Q,p,q,square):
    assert L>=5
    o=n+1-A-T
    U=(A-Q)*(T-Q)if Q else 0
    if min(A-r,T-s)**2<=z or max(r,s)>=square:return (10**9,10**9)
    def limit(a,i):
        if not i:return 0
        b=A+T-a
        return min(z//(a-i),(z-U)//(Q-i)if Q else z,b-square)
    def slot(a,b,i,x,used):
        arr=rates(n,a,b,i,z,x,used,square)
        w=(o+x)*(n-2-used)-comb(o+x,2)+z-(a-i)*x
        old=4*(w+slots111.counts5(n,a,b,i,z,x))
        # New counted unit is 1/12. Every marked pair and every skipped
        # prior degree accrues at least three units.
        return tuple(min(3*v,old)*q-12*p*x for v in arr)
    piv=slot(A,T,0,0,0)
    wet=dry=0
    def side(a,b,k,t,d,X):
        opt=[[None]*(X*k+1)for _ in range(X+1)]
        opt[0][0]=(0,0,0)
        for i in range(1,k+1):
            tab=[[None]*(X*k+1)for _ in range(X+1)]
            buf=[None]*(X*k+1)
            for u in range(min(X,limit(a,i))+1):
                pay=slot(a,b,i,u,i+min(i-1+d,t))
                cut=3*q*(k-i+max(0,t-i+1-d))*u
                for x in range((i-1)*X+1):
                    if opt[u][x]is not None:
                        if buf[x]is None:buf[x]=opt[u][x]
                        else:buf[x]=tuple(map(max,buf[x],opt[u][x]))
                    if buf[x]is not None:
                        a0,a1,a4=buf[x];b0,b1,b4=pay
                        tab[u][x+u]=(a0+b0-cut,a1+b1-cut,max(a0+b4,a4+b0)-cut)
            opt=tab
        return tuple(opt[X])
    low=[side(A,T,r,s,0,x)for x in range(limit(A,r)+1)]
    high=[side(T,A,s,r,1,y)for y in range(limit(T,s)+1)]
    for X,a in enumerate(low):
        for Y,b in enumerate(high):
            cap=z-X*(A-1-r)-Y*(T-1-s)+X*Y
            if Q:cap=min(cap,z-U-X*(Q-1-r)-Y*(Q-1-s))
            if cap<X+Y:continue
            best=-10**9
            c0,c1,c4=piv
            for t,h in enumerate(a):
                if h is None or t>cap:continue
                a0,a1,a4=h
                for f in b[:cap-t+1]:
                    if f is None:continue
                    b0,b1,b4=f
                    best=max(best,c1+a1+b1,c4+a0+b0,c0+a4+b0,c0+a0+b4)
            if best< -10**8:continue
            fee=save(n,L,A,T,r,s,Q,X,Y)
            wet=max(wet,best-3*q*fee)
            dry=max(dry,best)
    return wet//6,dry//6
