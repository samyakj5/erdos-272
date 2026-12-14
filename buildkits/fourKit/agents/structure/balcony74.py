"""Widen the upper coverage square by one row, conditional on the strip."""
from pathlib import Path
import os
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from petal64 import potential
from petals67 import root_limit, rooted
import sys
base=Path(__file__).resolve().parents[2]/'independent'/'next279'/'fjord'/'algebra'
sys.path.insert(0,str(base))
from fern56 import *
import fern56 as main
from cloud56 import terms as prior_terms, priced, tail, ceiling
from double67 import doubled
from hush71 import allowance
from edge73 import edge
from extend74 import endpoint
import cloud56

def terms(n,L,a,t,r,s,i,z,x,used,Q):
    c,b=prior_terms(n,L,a,t,r,s,i,z,x,used,Q)
    if i==0 and x==0 and L>=4 and a+t==n+1:
        bound=2*doubled(a,t,z)
        c=min(c,bound);b=min(b,bound)
    return c,b

cloud56.terms=terms

# In an extended cut, leftward distances have upper cutoff Q+1,
# rightward distances upper cutoff Q. Keep the true corner unchanged.
@lru_cache(50000)
def wider(n,L,A,T,z,r,s,p,q,Q,shift):
    corner=(A-Q)*(T-Q)
    if min(A-r,T-s)**2<=z:return 10**12
    def col(a,b,k,j,opp,l,i):
        d=a-i
        x=min(j,z//d,(z-corner)//(Q-i))
        u=v=-10**9
        for w in range(x+1):
            c,b1=terms(n,L,a,b,k,opp,i,z,w,i+min(opp,i-1+l)if i else 0,Q)
            if i:
                prev=min(opp,i-1+l)
                J=Q+shift*l+p//i
                if J<b-w:
                    g=(J-prev)*(n+1-a-b+w)+z-w*d-(a-Q)*max(0,b-1-J-w)
                    c=min(c,2*g)
                    b1=min(b1,2*g)
            u=max(u,q*c-2*p*w)
            v=max(v,q*b1-2*p*w)
        return u,max(0,u-v)
    c0=col(A,T,r,0,s,0,0)
    def calc(x,y):
        tot=c0[0];delta=[[c0[1]],[]]
        for k,side in ((r,0),(s,1)):
            for j in range(1,k+1):
                u,v=col(T,A,s,y,r,1,j)if side else col(A,T,r,x,s,0,j)
                tot+=u
                delta[j%2].append(v)
        return (tot-min(sum(sorted(d,reverse=True)[:2])for d in delta))//2
    if not r:return calc(0,z//(T-s))
    return max(calc(x,(z-(A-r)*x)//(T-s-x))for x in range(z//(A-r)+1))

@lru_cache(50000)
def narrow(n,L,A,T,z,r,s,p,q,Q):
    corner=(A-Q)*(T-Q) if Q else 0
    if min(A-r,T-s)**2<=z:return 10**12
    def col(a,b,k,j,opp,l,i):
        d=a-i
        x=min(j,z//d)
        if Q:x=min(x,(z-corner)//(Q-i))
        if i and i<k:x=min(x,(z-(a-k)*j)//(k-i))
        u=v=-10**9
        for w in range(x+1):
            c,b1=terms(n,L,a,b,k,opp,i,z,w,i+min(opp,i-1+l)if i else 0,Q)
            if i and Q:
                prev=min(opp,i-1+l)
                J=Q+p//i
                if J<b-w:
                    g=(J-prev)*(n+1-a-b+w)+z-w*d-(a-Q)*max(0,b-1-J-w)
                    c=min(c,2*g)
                    b1=min(b1,2*g)
            u=max(u,q*c-2*p*w)
            v=max(v,q*b1-2*p*w)
        return u,max(0,u-v)
    c0=col(A,T,r,0,s,0,0)
    def calc(x,y):
        tot=c0[0];delta=[[c0[1]],[]]
        for k,side in ((r,0),(s,1)):
            for j in range(1,k+1):
                u,v=col(T,A,s,y,r,1,j)if side else col(A,T,r,x,s,0,j)
                tot+=u
                delta[j%2].append(v)
        return (tot-min(sum(sorted(d,reverse=True)[:2])for d in delta))//2
    if r:return priced(n,L,A,T,z,r,s,p,q,Q)
    return max(calc(0,y) for y in range(z//(T-s)+1))

@lru_cache(50000)
def extra(A,T,z,Q,r,s,t,p,b,light,shift):
    if not t:return 0
    u=(A-Q)*(T-Q)
    count=(Q-r+shift-1)*t
    left=p-count
    assert left>=0 and Q-1>s
    best=0
    for x in range(min(Q-1-s,(z-u)//(A-Q-shift+1))+1):
        charged=x*(A-Q-shift+1)
        span=Q-s-x
        stride=span if left*b<=p*(Q-1-s) else 1
        for D in range(charged,z-u+1,stride):
            # D counts degrees on the right between s-t and Q.
            # Use the larger stride only at nonpositive slope between changes of v.
            v=(D-charged)//span
            reb=b*count*v+left*D*b//(Q-1-s)-p*D
            held=shift*t*(T-Q+x)
            if light:
                held=sum((T-Q+x+int((i+j)%2==0 and i+2*j<T))//2 for j in range(s-t+1,s+1)for i in range(Q,Q+shift))
            best=max(best,b*held+min(0,reb))
    return best

def extend(n,L,A,T,z,e,Q,r,s,limit,dbg=False):
    if s==0 or Q>=min(A,T):return False
    o=n+1-A-T;u=(A-Q)*(T-Q)
    for shift in range(1,min(A-Q,6)+1):
        if (A-Q-shift+1)*(Q-s)<=z-u:return False
        for j in range(s+1):
            p=e-r*Q-j*(Q+shift)+r*j
            if p<(s-j)*(Q-r+shift-1):continue
            b=Q-1-max(r,j)
            w=wider(n,L,A,T,z,r,j,p,b,Q,shift)
            fee=extra(A,T,z,Q,r,s,s-j,p,b,not o and L>=4 and 2*Q+j+1>=A,shift)
            v=(w+p*(z-u)+fee)//b+o*p
            if not o and L>=4:
                v=min(v,edge(A,T,z,r,j,Q,e)+(p*(z-u)+fee)//b)
            if dbg:print('extended' ,A,T,r,s,j,shift,'H',p,'fee',fee//b,'cost',v)
            if v>limit:
                if j<s:return False
                break
        else:return True
    return False

def rearrange(b,H,D):
    h,q=divmod(H,b)
    a,r=divmod(D,b)
    return h*D+q*a+max(0,q+r-b)

@lru_cache(8000)
def collision_tab(A,T,H,b,D,o,first,wide):
    out=[0]*(D+1)
    direct=first and T-D//b>5 and 2*(D//b)<T-1
    for W in range(max(1 if not wide else isqrt(H-1)+1,(H+b-1)//b),min(b,H if wide else isqrt(H-1))+1):
        h,p=divmod(H,W)
        m=[0]*b
        for i in range(1,W+1):
            g=i+1
            m[i-1]=4*(h+(i<=p))
            if first:
                if direct and i==1 and W>=3:m[i-1]-=4
            else:
                if (2*i+1<=W)and(T-D//(b+1-i)>1+2*g):m[i-1]-=2
                if 2*i+1>=A+o and (i+2<T or i+2>=T+o):m[i-1]-=1
        sm=m[-1]
        val=[sm*min(T-1,d)for d in range(D+1)]
        for j in range(2,b+1):
            sm+=m[-j]
            for d in range(j,D+1):
                c=val[d-j]+sm
                if c>val[d]:val[d]=c
        for d,u in enumerate(val):out[d]=max(out[d],u)
    return tuple(out)

def adjusted(A,T,H,b,D,o):
    best=0
    for large,other in [(False,True),(True,False),(True,True)]:
        left,firstleft=(collision_tab(A,T,H,b,D,o,f,large)for f in [False,True])
        right,firstright=(collision_tab(T,A,H,b,D,o,f,other)for f in [False,True])
        for i in range(D+1):
            j=D-i
            best=max(best,min((left[i]+right[j])//4,firstleft[i]//4+rearrange(b,H,j),firstright[j]//4+rearrange(b,H,i)))
    return best

def test(n,L,o,z,e,a,limit,dbg=False,amin=0):
    if o>25 or n+1-o<2*a or a-isqrt(z)<=isqrt(e):return False
    for Q in range(a-isqrt(z),a+1):
        R=a-Q
        if R*(n+1-o-a-Q)>z:continue
        mmax=2*Q-ceiling(4*(Q*Q-e))
        if mmax>=Q-1 or mmax>12:return False
        for m in range(mmax+1):
            for r in range(m+1):
                s=m-r
                H=e-m*Q+r*s
                if H<0:continue
                b=Q-1-max(r,s)
                if (a-1-max(r,s))**2<=z:return False
                for A in range(a,n+2-o-a):
                    T=n+1-o-A
                    if abs(A-T)<amin:continue
                    U=(A-Q)*(T-Q) if R else 0
                    if U>z:continue
                    w=priced(n,L,A,T,z,r,s,H,b,Q if R else 0)
                    val=(w+H*(z-U))//b+tail(o,e,Q,m,H)
                    if val>limit and m and not r*s:
                        y=narrow(n,L,A if not r else T,T if not r else A,z,0,m,H,b,Q if R else 0)
                        val=min(val,(y+H*(z-U))//b+tail(o,e,Q,m,H))
                    if L>=4 and val>limit and m:
                        val=min(val,min(potential(n,A,T,z,r,s),rooted(n,A,T,z,r,s,Q if R else 0))+H*(z-U)//b+tail(o,e,Q,m,H))
                    if not m:
                        val=min(val, w//b+rearrange(b,H,z-U)+tail(o,e,Q,m,H))
                    if not m and val>limit and H<=b*b and H>0 and L>=4:
                        val=min(val,w//b+adjusted(A,T,H,b,z-U,o)+o*H)
                    if val>limit and L>=4 and not o and H>0:
                        used=r*(z//(A-r))+s*(z//(T-s))
                        save=allowance(A,T,H,Q,z-U,o,r,s,used)
                        val=min(val,(w+H*(z-U)-save)//b+o*H)
                    if val>limit and L>=4 and not o:
                        aroot=edge(A,T,z,r,s,Q if R else 0,e)
                        cut=allowance(A,T,H,Q,z-U,o,r,s,0)
                        val=min(val,aroot+(H*(z-U)-cut)//b)
                    if val>limit and not m and 0<o<=4 and val-limit<=12:
                        if endpoint(A,T,o,H,b,z-U,limit-w//b):continue
                    if val<=limit:continue
                    if dbg:print('old',Q,A,T,r,s,H,val,limit)
                    if R and (extend(n,L,A,T,z,e,Q,r,s,limit,dbg) or extend(n,L,T,A,z,e,Q,s,r,limit,dbg)):continue
                    return False
    return True

old=main.gates
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    v=old(B,G,limit,level,refined,dbg,early)
    n,k,h=B.N,B.K,B.H
    goal=(B.budget4()+G.minimum(n))//4
    if not level or v[0]<=goal or G.hi!=G.lo or k!=4 or h!=4:return v
    if G.hz-G.lz>32 or G.he-G.le>32:return v
    X=Geometry(B,G,level)
    a=min(X.A,X.T);L=B.lower()
    loss=dart3.loss(n,L,h)
    lb=max(0,loss-dart3.long((n+1)//2,L)+dart3.long((n+1)//2,h))
    rawcost=star(n,1,h)+star(n-1,1,3)+n-4
    bonus=gain(B)-1 if B.branch==1 and rawcost<=goal+loss else 0
    if test(n,L,G.hi,G.hz,G.he,a,goal+lb+bonus,dbg,G.la):return goal,0,'balcony74'
    return v
step16.gates=main.gates=gates

if __name__=='__main__':
    n,k,*p=[int(v)for v in sys.argv if v.isdigit()]
    main.sweep(n,k,p or [41,42,43])
