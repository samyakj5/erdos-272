"""A four-slot bound through selected roots, with at most four rich exceptions if k=h=4."""
from math import comb
from functools import lru_cache
from collections import Counter
from radial115 import profiles
import slots111,guard99,guard89

@lru_cache(20)
def sparse(n):
    rows=[(X,M) for X,M,y in profiles(n)[0]if y is None]
    count=Counter(p for X,M in rows for p in M)
    ans=[]
    for X,M in rows:
        key=max(M,key=lambda p:(count[p],p))
        pos=min([n]+[t for t in X if t>0])
        ans.append((-min(X),max(X),pos,tuple(tuple(sorted(p))for p in M),key,4-len(M),tuple(X)))
    return tuple(ans)

@lru_cache(70000)
def rare(n,A,T,i,z,u,used,act):
    o=n+1-A-T
    lo=A-i-1;hi=T+i-1-u
    spare=z-(A-i)*u
    marks={}
    for l,r,pos,miss,key,fee,X in sparse(n):
        if act and not any(x%2 and abs(x-i)<act for x in X):continue
        if pos<=used or max(0,l-lo)+max(0,r-hi-u)>o or marks.get(key,0)>=fee:continue
        for a,b in miss:
            if a< -lo or b>hi:continue
            if not (a<0 and b>i and (lo+1+a)*(hi+1-b)<=spare):break
        else:marks[key]=fee
    return sum(marks.values())

import pack140 as pack

@lru_cache(100000)
def rates(n,A,T,i,z,u,used,square,corner,act):
    o=n+1-A-T
    lo=A-i-1;hi=T+i-1-u
    spare=z-(A-i)*u
    L=lo+o;R=hi+u+o
    DL=L//3;DR=R//3
    if DL>lo or DR>hi or max(DR-i,DL+i)>=square:
        return (10**8,)*3
    P=max(4,pack.up(lo,hi+u,used,o,act,i))
    pa=pack.match(lo,R,used,1,act,i)
    pb=pack.match(L,hi,used,-1,act,i)
    unmatched=0
    for narrow,other,adj in ((lo,hi,lo),(hi,lo,hi-used)):
        for d in range(narrow+1,min(L,R,max(L,R)//2)+1):
            score=adj if d>other else min(adj,spare//(other+1-d))
            unmatched+=score*(int(2*d<=L)+int(2*d<=R))
    if act:
        DL=max(0,min(DL,act-i-1));DL-=int(DL>0 and DL%2==0)
        DR=max(0,min(DR,act+i-1));DR-=int(DR>0 and DR%2==0)
    aL=lo+1-DL;aR=hi+1-DR
    bound=[0]*3
    for a in range(min(A-square,spare//aR)+1 if DR>used else 1):
        for b in range(min(T-u-square,spare//aL)+1):
            imp=spare+a*b-a*aR-b*aL
            if corner:
                # Exclude the forced part of each uncovered label row.
                extra=spare-(A-square)*(T-u-square)-a*(square+i-DR)-b*(square-i-DL)
                imp=min(imp,extra)
            if imp<0:continue
            for j,(cheap,premium,k)in enumerate(((2,P,1),(4,min(P,5),4),(4,P,4))):
                ext=cheap*(o+u)+min(o+u,k)*(premium-cheap)
                inner=cheap*(a+b)+min(a+b,max(0,k-o-u))*(premium-cheap)
                bound[j]=max(bound[j],ext+min(inner,imp+a+b,a*pa+b*pb))
    r=rare(n,A,T,i,z,u,used,act)+unmatched
    w=(o+u)*(n-2-used)-comb(o+u,2)+spare
    return tuple(w+r+c for c in bound)

import nearest119,odd139,guard139
from active99 import none
@lru_cache(80000)
def save(n,L,A,T,r,s,Q,X,Y,mode,R):
    o=n+1-A-T
    bound=10**6
    for left in range(o+1):
        p=left+A-1
        x=left+Y;y=o-left+X
        a=p-Q+1 if Q else 0;b=n-p-Q if Q else 0
        first=p-r;last=p+s
        d=3 if mode<0 else 2
        for mask,u,u2 in guard89.options(n,L,first,last,x,y,a,b,left,o-left,d):
            if mode>=0 and mask and not any((r-i)%2==mode for i in range(r+s+1)if mask>>i&1):continue
            c=mask.bit_count()
            bound=min(bound,max(min(4,c)*u,min(2,c)*u2))
    bonus=4*none(n,L,A,T,R,2) if mode<0 else 0
    return max(bound+bonus,guard139.joint(n,L,A,T,r,s,Q,X,Y,mode,R))

@lru_cache(80000)
def reduction(a,b,z,Q,i,used,x,R):
    if not Q:return 0
    current=z-(a-i)*x
    U=(a-Q)*(b-x-Q)
    C=nearest119.cap(0,i,tuple(range(1,used+1)),current,1-a+i,b+i-x,Q,((2,R,1-i%2),))
    return max(odd139.gain(a,b,z,Q,i,used,x,R),U-4*C)

@lru_cache(35000)
def bill(n,L,A,T,z,r,s,Q,p,q,square,mode,R):
    assert L>=5
    o=n+1-A-T
    U=(A-Q)*(T-Q)if Q else 0
    if min(A-r,T-s)**2<=z or max(r,s)>=square:return (10**9,10**9)
    def limit(a,i):
        if not i:return 0
        b=A+T-a
        return min(z//(a-i),(z-U)//(Q-i)if Q else z,b-square)
    def slot(a,b,i,x,used):
        arr=rates(n,a,b,i,z,x,used,square,bool(Q),R if mode>=0 and i%2!=mode else 0)
        w=(o+x)*(n-2-used)-comb(o+x,2)+z-(a-i)*x
        old=4*(w+slots111.counts5(n,a,b,i,z,x))
        # New counted unit is 1/12. Every marked pair and every skipped
        # prior degree accrues at least three units.
        gain=3*reduction(a,b,z,Q,i,used,x,R)if mode>=0 and i%2!=mode else 0
        return tuple((min(3*v,old)-gain)*q-12*p*x for v in arr)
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
            fee=save(n,L,A,T,r,s,Q,X,Y,mode,R)
            wet=max(wet,best-3*q*fee)
            dry=max(dry,best)
    return wet//6,dry//6


def test(n,L,A,T,z,r,s,Q,p,q,limit,tail):
    for R in range(Q,max(4,r,s),-1):
        for mode in (-1,0,1):
            value=bill(n,L,A,T,z,r,s,Q,p,q,Q,mode,R)[0]
            if (value+tail)//(2*q)>limit:break
        else:return True
        if mode<0:return False
    return False
