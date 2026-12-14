from functools import cache
from jetpay61 import exposure
@cache
def bar(n,g,t):
    A=[n]* (n+1)
    for m in range(n,g,-1):
        free=n-m
        base=0
        w=m-g-1
        for l in range(w//2+1):
            r=w-l
            if exposure(g,l,t,free)+exposure(g,r,t,free)<=base:continue
            base=max(base,max(exposure(g,l,t,i)+exposure(g,r,t,free-i)for i in range(free+1)))
        A[m]=free+base
        if m<n:A[m]=max(A[m],A[m+1])
    return A
@cache
def limit(n,g,t,z):
    A=bar(n,g,t)
    return max([0]+[i for i in range(g+1,n+1)if A[i]>=n-2-z])
from multigrid64 import *
from toll import groups
from small_center import phi
from functools import lru_cache
from jetpay63 import delta
from plus import rebate
@cache
def patterns(n,g,d,t,nu):
    R=n-g-1;u=g//d
    A=[i-sum(1 for h in nu if u%h==0 for j in range(1,t+1)if gcd(j,h)==1 and i>=j*(u//h)) for i in range(R//d+1)]
    out=[0]*(n+1)
    for k in range(R//d+1):
        z=min(A[i]+A[k-i]for i in range(k//2+1))
        assert z>=0
        out[z]=u+1+k
    for i in range(1,n+1):out[i]=max(out[i-1],out[i])
    return out
@cache
def raw(n,L,h,t):
    # b >= spent slots in one partner class from assigned passive progressions
    D=(n-1)//(L-1)
    longD=(n-1)//(h-1)
    table={}
    for g in range(1,n):
        for den,nu,w in cart(g):
            bd=sum(map(lambda u:phi[u],den[1:]))-w
            b=w-(t-1)*bd
            for v,k in nu.items():
                r=min(2*t,(n-1-g)//(g//v))
                b-=k*r-rebate(v,t,r)
            C=[(g//u,u,patterns(n,g,g//u,t,tuple(nu))) for u in den if g//u<=D]
            if not C:continue
            for z in range(n-1-g+1):
                a=[0]*(2*D-1)
                for d,u,A in C:
                    m=A[z]
                    if d==1:m=min(m,limit(n,g,t,b+z))
                    a[d-1]=maxcount(m,u,L if d>1 else 3)
                    if d>1 and h>L:a[D+d-2]=a[d-1]-maxcount(m,u,h)
                if any(a):
                    k=tuple(a)
                    v=b+z
                    if v<table.get(k,n+100):table[k]=v
    return tuple(table.items())
@cache
def plans(n,L,h,t,eta):
    D=(n-1)//(L-1)
    out=[]
    for Z,P in raw(n,L,h,t):
        out.append((Z,max(0,eta-(n-2)+P)))
    return out

@cache
def lp(n,L,h,t,eta0,eta,X,Y,Q,cap0):
    # on-first-hits within c in increasing distance, so each gap occurs twice and each progression step at most twice across those classes. 
    D=(n-1)//(L-1)
    on=plans(n,L,h,1,eta0);off=plans(n,h,h,t,eta)
    weights=[Q]+[long((n-1)//d+1,h)for d in range(2,D+1)]+[long((n-1)//d+1,L)-long((n-1)//d+1,h)for d in range(2,D+1)]
    C=[t*x for x in weights]+[-2*t]*D+[-t*X,-Y]
    duty=[]
    for a,z in on:
        r=list(a)+[-int(a[i]>0)for i in range(D)]+[-1,0]
        for i in range(1,D):r[i]-=a[D-1+i]
        duty.append((r,z))
    duty+=[([t*x for x in a[:(len(a)+1)//2]]+[0]*(len(C)-2-(len(a)+1)//2)+[0,-1],z)for a,z in off]
    A=[]
    for i in range(len(weights)):
        a=[0]*len(C);a[i]=1;A.append((a,1))

    spar=[(j,tuple((i,u)for i,u in enumerate(a[:-2])if u),z,-2 if a[-2] else -1)for j,(a,z)in enumerate(duty)]
    def price(w):
        Ls={}
        for j,a,z,r in spar:
            b=sum(p*w[i] for i,p in a)-z-w[r]
            if b<=0:continue
            key=(r,tuple(i for i,_ in a))
            if b>Ls.get(key,(0,))[0]:Ls[key]=b,j
        return [j for _,j in sorted(Ls.values(),reverse=True)[:24]]
    seen=set()
    prop=[1]*len(weights)+[0]*(D+2)
    for _ in range(12):
        cc=set(price(prop))-seen
        if not cc:break
        A.extend(duty[i]for i in sorted(cc))
        seen.update(cc)
        prop=simplex(A,C)
    val=[max(0,round(x*PREC))for x in prop[:-2]]
    for i in range(len(weights)):val[i]=min(val[i],PREC)
    # check every sign and every constraint over integers
    b=e=0
    for _,a,z,r in spar:
        q=sum(p*val[i] for i,p in a)-z*PREC
        if r==-2:b=max(b,q)
        else:e=max(e,q)
    return -2*t*sum(val[len(weights):])+t*(sum(x*y for x,y in zip(weights[1:],val[1:]))-X*b)-Y*e,t*val[0],b,e
@cache
def slab(n,L,h,t,eta0,eta,X,Y):
    return tuple(lp(n,L,h,t,eta0,eta,X,Y,p,0)for p in [n*n//5])
def savings(n,L,h,t,eta0,eta,X,Y,Q):
    return max(0,max((w+v*Q+PREC-1)//PREC for w,v,*_ in slab(n,L,h,t,eta0,eta,X,Y)))
@lru_cache(50000)
def net(n,L,h,t,F0,Fq,Y,Q):
    # At most h through-c pairs and Y off-c pairs. Q an upper bound on ordinary intervals.
    a=delta(n,1,F0);b=delta(n,t,Fq[:4])
    return min(t*F0[-1]-savings(n,L,h,t,a,b,h,Y,Q),
                t*(h*(n-2)-h*(h-1)//2)-savings(n,L,h,t,n-2,b,h,Y,Q))
def test(n,h,L,F0,F1,F2,Y,C1,C2,Q,roof,minstep):
    return any(net(n,minstep,h,t,tuple(F0[:h+1]),tuple(Fq),Y,Q)+cap<t*(roof+1) for t,Fq,cap in [(1,F1,C1),(2,F2,C2)])

