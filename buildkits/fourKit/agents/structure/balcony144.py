"""Widen the upper coverage square by one row, conditional on the strip."""
from pathlib import Path
import os
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from petal64 import potential
from petals82 import root_limit, rooted
import sys
base=Path(__file__).resolve().parents[2]/'independent'/'next279'/'fjord'/'algebra'
sys.path.insert(0,str(base))
from fern63 import *
import fern63 as main
from cloud56 import terms as prior_terms, priced, tail as oldtail, ceiling
from double77 import doubled
from hush84ref import allowance
from hush91ref import allowance as allow5
from edge77 import edge,bill
from extend74 import endpoint
import slots111,slots134,four120,short125
import proj144
import proj105
import proj104
import profit96,active99
import group143
import cache129,weight130,slots140
import cloud56,edge80,edge89,slots87,weight109a,weight144a
if '--fast84' in sys.argv or '--audit84' in sys.argv:
    from hush84 import allowance,endpoint
    from hush91 import allowance as allow5

@lru_cache(100000)
def allowed(e,Q,m,H):
    # For each g, one avoider hits at most four core residues.
    gmax=min(2*Q-2,Q-1+e//(Q-1))
    x=max(0,min(gmax-m-1,Q-2+H//(Q-1)))
    cap=0
    for t in range(2,x+2):
        count=min(4,t-1)
        if t*t>4*H:
            d=isqrt(t*t-4*H-1)+1
            count=min(count,2*((t-d)//2))
        cap+=count
    return x,cap

def single(o,e,Q,m,H):
    if o<=0 or H<=0:return 0
    x,c=allowed(e,Q,m,H)
    p=1 if o==2 else max((o+1)//2,2+(o-2)//(m+3))
    return min(H*o,o*c,o*x+(H-x)*p)
def tail(o,e,Q,m,H):
    if o<=0 or H<=0:return 0
    x,c=allowed(e,Q,m,H)
    if o==1:return min(H,c)
    p=1 if o==2 else max((o+1)//2,2+(o-2)//(m+3))
    return min(H*o,o*x+(H-x)*p,(o*H+o*c)//2)
def half(o,e,Q,m,H):
    return (o*H+min(single(o,e,Q,m,H),profit96.gain(o,e,Q,m,H))+1)//2

def spent(A,T,z,r,s,Q,e,p=0,q=1,*,L):
    value=bill(A,T,z,r,s,Q,e,p,q)
    if L>=5:
        value=min(value,edge80.bill(A,T,z,r,s,Q,e,p,q))
    return value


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
                v=min(v,(spent(A,T,z,r,j,Q,e,L=L)//2)+(p*(z-u)+fee)//b)
                if v>limit:
                    rows=p-shift*(s-j)
                    charge=allowance(A,T,rows,Q,z-u,o,r,j,r*(z//(A-r))+j*(z//(T-j)))
                    fee2=0
                    for i in range(Q,Q+shift):
                        for y in range(j+1,s+1):
                            M=min(Q-y-1,(z-u)//(A-i))
                            def price2(x):
                                a=T-Q+x
                                b=(z-u-x*(A-i))//(Q-y-x)
                                return b+(min(a,(a+int((i+y)%2==0 and i+2*y<T))//2)if 2*i+y>=A else a)
                            fee2+=max(price2(x)for x in range(M+1))
                    v=min(v,(spent(A,T,z,r,j,Q,e,rows,b,L=L)+2*(rows*(z-u)-charge))//(2*b)+fee2)
            if dbg:print('extended'  ,A,T,r,s,j,shift,'H',p,'fee',fee//b,'cost',v)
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
    if o>25 or n+1-o<2*a or a-isqrt(z)<=0:return False
    zbase=z
    for Q in range(a-isqrt(z),a+1):
        z=zbase
        R=a-Q
        if R*(n+1-o-a-Q)>z:continue
        if Q*Q<=e:return False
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
                    z=min(zbase,(A-1)*(T-1)-(Q-1)**2)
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
                    if val>limit and L>=4 and H>0:
                        used=r*(z//(A-r))+s*(z//(T-s))
                        save=(allow5 if L>=5 else allowance)(A,T,H,Q,z-U,o,r,s,used)
                        val=min(val,(w+H*(z-U)-save)//b+half(o,e,Q,m,H))
                    if val>limit and L>=4:
                        aroot=edge89.bill(n,L,A,T,z,r,s,Q if R else 0,e,H,b) if o else spent(A,T,z,r,s,Q if R else 0,e,H,b,L=L)
                        if L>=5:
                            disc,drys=slots111.bill(n,L,A,T,z,r,s,Q if R else 0,H,b)
                            aroot=min(aroot,disc)
                        cut=(allow5 if L>=5 else allowance)(A,T,H,Q,z-U,o,r,s,r*(z//(A-r))+s*(z//(T-s)))
                        val=min(val,(aroot+2*(H*(z-U)-cut))//(2*b)+half(o,e,Q,m,H))
                        val=min(val,(aroot+2*H*(z-U))//(2*b)+tail(o,e,Q,m,H))
                    if val>limit and L>=4 and 0<o<=6:
                        aroot=min(aroot,weight109a.bill(n,L,A,T,z,r,s,Q if R else 0,H,b))
                        val=min(val,(aroot+2*(H*(z-U)-cut))//(2*b)+half(o,e,Q,m,H))
                        val=min(val,(aroot+2*H*(z-U))//(2*b)+tail(o,e,Q,m,H))
                    if val>limit and L>=4 and 0<=o<=9 and (o or ((z<280 and m<=8 and Q<=a) or L>=5)):
                        wet,dry=weight144a.bill(n,L,A,T,z,r,s,Q if R else 0,H,b,Q) if L<5 or (m<=4 and z<165) else (10**9,10**9)
                        if L>=5:
                            cost4,raw4=slots134.bill(n,L,A,T,z,r,s,Q if R else 0,H,b,Q)
                            wet=min(wet,cost4)
                            dry=min(dry,drys,raw4)
                        aroot=min(aroot,wet)
                        val=min(val,(aroot+2*(H*(z-U)-cut))//(2*b)+half(o,e,Q,m,H))
                        val=min(val,(aroot+2*H*(z-U))//(2*b)+tail(o,e,Q,m,H))
                        if val>limit and abs(A-T)>1:
                            fees=tilt128.fees(n,L,A,T)
                            middle=min(dry-2*b*sum(fees),aroot-2*b*sum(fees[6:]))
                            val=min(val,(middle+2*(H*(z-U)-cut))//(2*b)+half(o,e,Q,m,H))
                        if val>limit and o and L==4 and abs(A-T)>1:
                            temp=weight130.bill(n,L,A,T,z,r,s,Q if R else 0,H,b,Q)
                            val=min(val,(temp+2*(H*(z-U)-cut))//(2*b)+half(o,e,Q,m,H))
                            val=min(val,(temp+2*H*(z-U))//(2*b)+tail(o,e,Q,m,H))
                        if val>limit:
                            a2=active99.count2(Q,r,s,H)
                            ext=min(half(o,e,Q,m,H),(o*a2+min(o*a2,single(o,e,Q,m,H),profit96.gain(o,e,Q,m,H))+1)//2)
                            hit=(aroot+2*(H*(z-U)-cut))//(2*b)+ext
                            if hit<=limit:
                                lost=active99.none(n,L,A,T,Q,2)
                                off=(dry+2*(H*(z-U)-cut))//(2*b)+half(o,e,Q,m,H)-lost
                                val=min(val,max(hit,off))
                        if val>limit and H==0:
                            if proj144.trial(n,L,A,T,Q,r,s,e,H,0,0,aroot,dry,z-U,0,b,limit,dbg,z,bool(R)):continue
                        if val>limit and H>0 and H<240:
                            bonus=min(single(o,e,Q,m,H),profit96.gain(o,e,Q,m,H))
                            if proj104.extent(n,L,o,A,T,Q,r,s,e,H,half(o,e,Q,m,H),bonus,aroot,dry,z-U,cut,b,limit):continue
                            if proj105.trial(n,L,A,T,Q,r,s,e,H,half(o,e,Q,m,H),bonus,aroot,dry,z-U,cut,b,limit,dbg):continue
                            if proj144.trial(n,L,A,T,Q,r,s,e,H,half(o,e,Q,m,H),bonus,aroot,dry,z-U,cut,b,limit,dbg,z,bool(R)):continue
                    if val>limit and m and 1<=o<=6 and z<min(A-r,T-s):
                        for k in range(max(r,s)-1,-1,-1):
                            h=min(r,k);j=min(s,k)
                            work=weight109a.total(n,A,T,z,h,j)
                            if work>=10**6:continue
                            for i in range(k+1,max(r,s)+1):
                                if i<=r:work+=2*terms(n,L,A,T,r,s,i,z,0,i+min(i-1,s),Q if R else 0)[0]
                                if i<=s:work+=2*terms(n,L,T,A,s,r,i,z,0,i+min(i,r),Q if R else 0)[0]
                            val=min(val,work//4+(H*(z-U)-cut)//b+half(o,e,Q,m,H))
                            break
                    if val>limit and not m and 0<o<=4 and val-limit<=12:
                        if endpoint(A,T,o,H,b,z-U,limit-w//b):continue
                    if val<=limit:continue
                    if R and L>=4 and H:
                        cap=r*min(T-Q,(z-U)//(Q-r))+s*min(A-Q,(z-U)//(Q-s))
                        ext=half(o,e,Q,m,H)
                        cut=max(cut,group143.cut(A,T,Q,r,s,H,z-U,b,cap,L,o,ext))
                        if (aroot+2*(H*(z-U)-cut))//(2*b)+ext<=limit:continue
                    if R and L>=5 and slots140.test(n,L,A,T,z,r,s,Q,H,b,limit-half(o,e,Q,m,H),2*(H*(z-U)-cut)):continue
                    if dbg:print('old',Q,A,T,r,s,H,val,limit)
                    if R and (extend(n,L,A,T,z,e,Q,r,s,limit,dbg) or extend(n,L,T,A,z,e,Q,s,r,limit,dbg)):continue
                    return False
    return True

old=main.last51
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    v=old(B,G,limit,level,refined,dbg,early)
    n,k,h=B.N,B.K,B.H
    goal=(B.budget4()+G.minimum(n))//4
    if not level or v[0]<=goal or G.hi!=G.lo or k!=4 or h!=4:return v
    if G.hz-G.lz>32 or G.he-G.le>32:return v
    X=Geometry(B,G,level)
    a=min(X.A,X.T);L=B.lower()
    loss=dart3.loss(n,L,h)
    lb=four120.extra(n,goal) if B.branch==2 and B.pair else 0
    rawcost=star(n,1,h)+star(n-1,1,3)+n-4
    bonus=gain(B)-1 if B.branch==1 and rawcost<=goal+loss else 0
    if B.branch==1:bonus=max(bonus,short125.bonus(n,goal,gain(B)))
    if cloud56.cross(n,L,G.hi,G.hz,G.he,a)<=goal+lb+bonus:return goal,0,'cloud56'
    if test(n,L,G.hi,G.hz,G.he,a,goal+lb+bonus,dbg,G.la):return goal,0,'balcony144'
    return v
step16.gates=main.gates=gates


import time
def steps42(B,G,L,allow):
    # Same arithmetic as flank.stepcosts in agents/algebra/check42.
    n=B.N;k=B.K;V=B.V
    assert n==B.M and 42<=n<=69 and 1<=len(allow)<=4
    X=Geometry(B,G)
    R=max(0,min(X.A,X.T)-X.mid)
    lo,T=flank.base(n,k,V,L,tuple(allow))
    return [0,0]+[flank.bound(n,k,V,L,d,G.hi,G.hz,R,lo,T) for d in range(2,(n-1)//(L-1)+1)]
import tilt128

def steps128(B,G,L,allow):
    base=steps42(B,G,L,allow)
    if G.hi!=G.lo or G.la<=1 or G.hi>=B.N-1:return base
    assert L==B.lower() and B.H==B.K==4
    a=(B.N+1-G.hi+G.la)//2
    b=B.N+1-G.hi-a
    extra=tilt128.fees(B.N,L,a,b)
    return list(map(max,base,extra))

def sweep84(n,k,pairs,estimator=gates):
    assert 42<=n<=69 and k==4 and __debug__
    flank.stepcosts=steps128
    start=time.monotonic()
    bad=0;count=0
    for x in pairs:
        h,j=divmod(x,10)
        assert h==4 and 1<=j<=3
        B=march.Slender(n,n,k,k,h,h,False,min(2,j),j==3)
        calls=0
        def progress(*a,**kw):
            nonlocal calls
            calls+=1
            if calls%500==0:print('running',n,k,h,j,calls,a[1],round(time.monotonic()-start,2),flush=True)
            return estimator(*a,**kw)
        verifier.estimate=progress
        s,f=verifier.prove(B,maxboxes=60000)
        if f is None:print('PASS',n,n,k,h,h,j,s['boxes'],round(time.monotonic()-start,3),dict(s),flush=True)
        else:
            bad+=1
            print('FAIL',n,k,h,j,s['boxes'],f,flush=True)
        count+=1
    print('Sweep',n,n,k,10,count-bad,count,bad,round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':
    n,k,*p=[int(v)for v in sys.argv if v.isdigit()]
    sweep84(n,k,p or [41,42,43])
