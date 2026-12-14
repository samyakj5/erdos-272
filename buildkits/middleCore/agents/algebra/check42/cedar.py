"""Rooted rate, refined end counts, and repeated columns on short witnesses."""
from fir import *
import fir,lantern
from ranker import rawcover,gram
from twin import shortgain
import tariff,blade
from math import comb

@cache
def trim(n,s,o,z,a,L,t):
    u=a-L
    B=S.bnd(n,s)
    E=n
    if u>0:
        width=max(L,z//u)
        E=2*width
        if u*u>z:E=min(E,max(width+L,2*u-ceilroot(4*(u*u-z))))
        E=min(n,E+o)
    return max(0,min(B-2*t,(E-1)//s+1-t))

@lru_cache(60000)
def smaller(n,V,o,z,a):
    l=7;H,B=table9();total=0
    for d in range(1,(n-1)//(l-2)+1):
        b=S.bnd(n,d);v=(b-3)//(l-3)
        hub=endcost(b,d,o,[min(v,4)for v in H],l-1)+endcost(b,d,o,[max(0,v-4)for v in H],l)
        if d>=2:
            leaf=endcost(b,d,o,B,l)
            hub+=max(leaf,min(V,d-1)*v*B[1])
            if d>=3:hub=max(hub,3*leaf)
        total+=hub+2*max(0,b-2*l)
        if d%2==0:
            if (l-1)*d<n:
                h=trim(n,d//2,o,z,a,5*d//2,1)
                g=trim(n,d//2,o,z,a,5*d//2,3)
                w=trim(n,d//2,o,z,a,5*d//2,7)
                v0=2*h+g+w
                total+=v0+4*h+16
                if d>=4:total+=max(min(2,d//2-1)*v0,min(2*V,d)*v*3)
            total+=2*max(0,S.bnd(n,d//2)-14)
        if d%3==0 and (l-1)*d<n:
            total+=6*trim(n,d//3,o,z,a,3*d,1)
    return total

@cache
def little(B,t):
    assert 7<=B.K==B.U<=10 and B.H>=B.K and not B.through
    n=B.M;k=B.K;h=B.V
    def val(j,u,v):return rawcover(n,k,B.H,h,t,j,u,v)
    terms=[val(j,k-3,k)for j in range(1,k-3)]
    terms += [val(j,k-2,k-1)for j in range(2,k-2)]
    strong=max(shortgain(B),gain(B)-(n-2)-3)
    terms += [val(j,k-1,k-1)-t*(strong if j==k-3 else shortgain(B))for j in range(2,k-2)]
    j=k-2
    for b in range(1,j):
        r=k-int(B.H>k)
        v=star(n,t,h)+(b-1)*star(n,t,r)-r*comb(b,2)+(j-b)*star(n,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        terms.append(v+star(n,t,1)-j-t*strong)
    return min(adjcost(B,t),max(terms))

@cache
def dual(n,k,t):
    """Conditional hard cases on columns through a selected short overlap. h=k."""
    assert k==8 and 42<=n<=149
    j=k-2
    C=lambda b:star(n,t,b)
    # No selected pair with overlap 3..k-3.
    terms=[]
    for b in range(1,j):
        u=b*C(k)-k*comb(b,2)+(j-b)*C(k-b)-(k-b)*(comb(j,2)-comb(b,2))
        terms.append(u+2*C(2)-2*(2*j+1))
    for x in (k-2,k-1):
        for y in range(x,k):
            E=((k-x)**2+(k-y)**2)*C(1)
            if x==k-2:
                terms.append(E+min(x*C(y)-y*comb(x,2),y*C(x)-x*comb(y,2)))
            for u in (1,2):terms.append(E+rawcover(n,k,k,k,t,u,x,y))
    result=[(0,0,max(terms),INF)]
    for j in range(3,k-2):
        a=k-j
        rem=lambda t:a*star(n,t,a)-a*a*(a+2*j-1)//2
        for r in range(1,j):
            v=r*C(k)+(j-r)*C(k-r)-k*comb(r,2)-(k-r)*(comb(j,2)-comb(r,2))+rem(t)
            result.append((j,r,v,INF))
        # A full equal-support overlap with another intersecting petal.
        for b in range(1,a):
            e=b*C(a)-a*(j*b+comb(b,2))+(a-b)*C(a-b)-(a-b)*((a-b)*j+comb(a,2)-comb(b,2))
            result.append((j,-b,j*C(k)-k*comb(j,2)+e,INF))
    # The disjoint-petal classes have been removed, leaving a centered rank estimate.
    mass=max(k*s+max(n+gram(n-3*s,k),n+1+4*((n-k)//(k-2))) for s in range(n//3+1))
    result.append((7,7,INF,2*mass))
    return result

def improve(B,G,goal,level=2,limit=8,dbg=False):
    assert B.N==B.M and B.K==B.U==8 and B.branch==1 and not B.through
    n=B.N;V=B.V;k=B.K
    geometry=Geometry.near;Geometry.near=nr.inner_near
    original=ar.subtract
    oldgrid=ar.gridloss
    def project(B,L,allow):
        return sum(stepcosts(B,G,L,allow))
    X=Geometry(B,G,level)
    raw=blade.skyline(B,G)
    fee=smaller(n,V,G.hi,G.hz,min(X.A,X.T))
    region=tariff.projected(n,n,G)
    pg=region[0]+fee if region else -INF
    U=X.near(1)
    p=gain(B)-8
    def mixed(weight,short):
        if weight==INF:return INF
        if short:
            return pg+20*U+48*gain(B)+14*(weight-(n-2))
        return pg+20*U+48*8+14*weight
    def descend(L,ex,c,given,W,dbg):
        if c<=goal:return c
        held=[]
        for i in range(7):
            upper=min(c-sum(held),INF)
            if ex<INF:
                base=tariff.baseline(B,L,48,held)
                u=(4*((ex-base)//48+2)+1+B.budget4())//4+1
                upper=min(upper,u)
                if dbg:print('p48',L,i,c-goal,u-goal,ex,base,sum(held),given)
            if upper<=goal:return goal
            if i==6:break
            allow=[(goal+given+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L,allow)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
        return max(goal,upper)
    def price(B,X,L,W,prev,given,goal,dbg=False):
        prev=min(prev,raw-given)
        if prev<=goal:return prev
        if L==9:return descend(9,allowance(B,X,given),prev,given,W,dbg)
        assert L==8
        if B.H>8:
            ex=mixed(star(n,2,V),given==0)
            v=descend(8,ex,prev,given,W,dbg)
            if v<=goal:return v
            return min(v,original(B,X,L,W,prev,given,goal,dbg))
        if V!=8 or not given:return original(B,X,L,W,prev,given,goal,dbg)
        assert given==p
        rho=lantern.bounty(X)
        groups=[dual(n,k,t)for t in range(1,len(W)+1)]
        best=0
        for group in zip(*groups):
            j,r,_,weight=group[0]
            cap=min((q-rho+w)//t-p for t,((_,_,q,_),w)in enumerate(zip(group,W),1))
            if min(prev,cap)<=max(goal,best):continue
            ans=descend(8,mixed(weight,False),min(prev,cap),given,W,dbg)
            if dbg:print('cluster',j,r,'w',weight,'start',cap-goal,'end',ans-goal)
            best=max(best,ans)
        if best<=goal:return goal
        return min(best,original(B,X,L,W,prev,given,goal,dbg))
    ar.gridloss=project;ar.subtract=price
    try:
        return lantern.powerful(B,G,goal,level,limit,dbg)
    finally:
        ar.gridloss=oldgrid;ar.subtract=original;Geometry.near=geometry

def run(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if level and B.branch==1 and B.K==8:
        if early is None:early=(B.budget4()+G.minimum(B.N))//4
        if G.lo==G.hi and G.hi<B.N and G.la==G.ha and (B.N-G.hi+1-G.la)%2:
            return early,0,'parity'
        goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
        v=improve(B,G,goal,level,limit,dbg)
        if v[0]<=goal:return v[0],48,'cedar'
        return min((v[0],48,'pine'),spectrum.check(B,G,limit,level,refined,dbg,early))
    if B.K==8:return fir.lean(B,G,limit,level,refined,dbg,early)
    return spectrum.check(B,G,limit,level,refined,dbg,early)
spruce.fee9=smaller
lantern.adjcost=little
verifier.estimate=run


