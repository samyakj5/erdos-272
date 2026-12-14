"""Partial 9-member intersections and collapsed incidence columns."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from corr80 import *
import mosaic,narrowed,lantern,spindle,blade,reservoir
sixty.QT[9]=48
from limb import layers
@cache
def direct(M,t):
    items=sorted((sum(1<<p for p in ds),a//120)for a,ds,g in layers(M,t))
    items=[(u,p)for u,p in items if all(v==u and p==q or (v&u)!=v or q<p for v,q in items)]
    @cache
    def rec(i,used):
        if i==len(items):return (0,)*10
        s,p=items[i]
        a=rec(i+1,used)
        if s&used:return a
        b=rec(i+1,s|used)
        return (0,)+tuple(max(a[j],p+b[j-1])for j in range(1,10))
    a=rec(0,0)
    return tuple(max(a[i]+a[q-i] for i in range(q+1))for q in range(10))

def star(n,t,j):
    assert j<=9
    return (n-2)*j-comb(j,2)+(direct(n,t)[j] if t>1 else 0)
@lru_cache(20000)
def cover_two(M,k,h,t,j,u,v):
    a=u-j; b=v-j
    assert min(a,b,j)>0
    base=(j-1)*star(M,t,k)+star(M,t,h)-k*j*(j-1)//2
    return base+min(a*star(M,t,b)-b*a*(a+2*j-1)//2,
                    b*star(M,t,a)-a*b*(b+2*j-1)//2)

@cache
def many(n,k,t,tag,strict=False):
    first=lambda r:r*star(n,t,k)-k*comb(r,2)
    vals=[first(k-3)]
    vals += [cover_two(n,k,k,t,j,k-1,k-1) for j in range(2,k-3)]
    if strict:return max(vals)-(n-2)
    dense=max(0,tag-(n-2)-5)
    vals += [cover_two(n,k,k,t,j,k-2,k)-t*dense for j in range(1,k-2)]
    vals.append(cover_two(n,k,k,t,k-3,k-1,k-1)-t*dense)
    j=k-2
    for b in range(1,j):
        v=first(b)+(j-b)*star(n,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        vals.append(v+star(n,t,1)-j-t*dense)
    return max(vals)-(n-2)

@cache
def two(n,t,u,v,j,k=10):
    def missing(u):
        b=k-u
        return b*star(n,t,b)-b*b*(2*u+b-1)//2
    if j==0:base=min(u*star(n,t,v)-v*comb(u,2),v*star(n,t,u)-u*comb(v,2))
    else:base=cover_two(n,k,k,t,j,u,v)
    return base+missing(u)+missing(v)


@cache
def offset(n):
    return sum(min(4,2*max(0,S.bnd(n,d//2)-14))for d in range(2,(n-1)//5+1,2))
def safe_near(X,s):return narrowed.inner_near(X,s) if s else 0
Geometry.near=safe_near
spindle.install()
from ranker import regularunits,gram

def third9(n,t,j,b):
    k=9;a=k-j
    return b*star(n,t,k)-k*comb(b,2)+(j-b)*star(n,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))+a*star(n,t,a)-a*a*(a+2*j-1)//2

@cache
def heavy9(n,t):
    v=[cover_two(n,9,9,t,j,9,9)for j in (4,5)]
    v+=[third9(n,t,j,b)for j in (3,6,7)for b in range(1,j)]
    v+=[two(n,t,p,q,0,9)for p in (6,7)for q in (6,7,8)]
    v+=[two(n,t,8,8,j,9)for j in (1,2,3)]
    return max(v)

@cache
def light9(n,t):
    v=[third9(n,t,j,b)for j in (4,5,6)for b in range(1,j)]
    v+=[two(n,t,7,7,j,9)for j in range(6)]
    v+=[two(n,t,8,8,j,9)for j in range(1,7)]
    return max(v)

@cache
def midoff(n,o,z,a):
    save=0
    for d in range(2,(n-1)//5+1,2):
        pos=max(0,S.bnd(n,d//2)-6)
        blocks=(pos//2+2)//3+((pos+1)//2+2)//3
        n3=sixty.capextra(n,d,o,z,a,3)
        save+=8*min(blocks,(n3+8)//3)
    return save
@cache
def slots9(n,l):
    windows=sum((q-3)//(l-3)for d in range(1,(n-1)//(l-1)+1)
                for z in range(1,d+1)if(q:=1+(n-z)//d)>=l)
    return windows+(1 if l==8 else 2)*(n-2)+22+n//4

@cache
def faint9(n,t):
    return max([third9(n,t,j,b)for j in (4,5,6)for b in range(1,j)] +
               [two(n,t,7,7,j,9)for j in range(6)])
@cache
def burden(n):
    D=sum((n-2-i-j)//6 for i in range(9)for j in range(9))
    deg=sum((n-2-j)//6 for j in range(9))
    # Center AA^T at 6/5; allow all atom collisions.
    while (39*D)**2>n*(-39*D**2+(1200+360*deg)*D+4500*n):D-=1
    F=slots9(n,7)-(n-2)-22
    r=sum(min(4,2+(n-1)//d-9)for d in range(2,(n-1)//8+1))
    core6=sum((q-3)//3 for d in range(1,(n-1)//5+1)
                for z in range(1,d+1) if (q:=1+(n-z)//d)>=6)
    E=core6+n//2+n-2
    return D+n-2,F,r,E
@cache
def regularshort(n,u):
    return max(sum(min(i-g//d,2+(n-1)//d-i)
        for d in range(2,(n-1)//2+1) if not g%d
        for i in range(max(u,1+g//d),min(9,2+(n-1)//d)))for g in range(1,n))
@cache
def small5(n,t):
    return max(cover_two(n,9,9,t,j,5,9)for j in range(1,5))
import filterpair as peel
@cache
def altstar(n,t,j,K):
    assert K in (8,9) and t==2 and j<=9
    return (n-2)*j-comb(j,2)+peel.direct(n,t,K)[j]
@cache
def alt7(n):
    s=lambda q:altstar(n,2,q,8)
    return max(s(9)+(b-1)*altstar(n,2,9,9)-9*comb(b,2)+(7-b)*altstar(n,2,9-b,9)-(9-b)*(21-comb(b,2))for b in range(1,7))
@cache
def altfaint(n):
    s=lambda q:altstar(n,2,q,9)
    def hit(j,b):
        a=9-j
        return b*s(9)-9*comb(b,2)+(j-b)*s(9-b)-(9-b)*(comb(j,2)-comb(b,2))+a*s(a)-a*a*(a+2*j-1)//2
    def rays(j):
        a=7-j
        return j*s(9)-9*comb(j,2)+a*s(a)-a*a*(a+2*j-1)//2+4*s(2)-60
    return max([hit(j,b)for j in (4,5,6)for b in range(1,j)] + [rays(j)for j in range(6)])
def reserve6(X):
    n=X.B.N;o=X.G.hi
    a=min(X.A,X.T);q=X.mid
    r=n-5
    if 5*(n-o)>=3*(n-1) and 3*a>2*o and 2*(a-q)>o:
        r=min(r,max(n-a+10,2*q+1))
    z=X.G.hz;d=(n-1)//5;b=(n-a-q)//5;u=(n-a-q)//6
    if a>max(d,q+b,q+u,q) and (a-q)*(a-d)>z:
        U=a-q;V=a-d
        loss=max(U+V-ceilroot(4*(U*V-z)),z//(a-q-b))
        p=o+loss+10
        first=q+1 if q+(n-a-q)//3<a else 2*q+1
        outside=z//(a-q-u) if 6*(q+1)>n-a else loss
        h=first+o+outside+4
        r=min(r,max(p,h,2*q+1))
    return r
@cache
def split6(n,t):
    j=6
    def mis(u):return u*star(n,t,u)-u*u*(2*j+u-1)//2
    return max(third9(n,t,j,b)-mis(3)+mis(2)for b in range(4,6))
@cache
def partial6(n,t):
    def mis(u):return u*star(n,t,u)-u*u*(11+u)//2
    return max(third9(n,t,6,b)-mis(3)+mis(2)for b in range(1,6))
def reserve9(X):
    # All short are eight-sets containing the same AP7.
    n=X.B.N;o=X.G.hi
    a=min(X.A,X.T);q=X.mid
    r=n-7
    if 5*(n-o)>=3*(n-1) and 3*a>2*o and 2*(a-q)>o:
        r=min(r,max(n-a+3,2*q+1))
    z=X.G.hz;d=(n-1)//6;b=(n-a)//6
    if a>max(d,q+b) and (a-q)*(a-d)>z:
        loss=max(z//(a-q)+z//(a-d),z//(a-q-b))
        r=min(r,max(o+loss+3,2*q+1))
    return r
@cache
def overlap6(n,t):
    j=6
    def mis(u):return u*star(n,t,u)-u*u*(2*j+u-1)//2
    rates=[third9(n,t,j,b)-mis(3)+mis(2)for b in range(1,6)]
    rates.extend(cover_two(n,9,9,t,b,7,9)for b in range(1,7))
    # Repeated label x outside a common P6. Misses either use x and hit a
    # chosen extension avoiding x, or must contain two other fixed labels.
    rates.append(6*star(n,t,9)-9*15+star(n,t,2)-12+star(n,t,1)-7)
    return max(rates)
@cache
def through7(n,t):
    return max(third9(n,t,7,b)-2*star(n,t,2)+2*(2*7+1)for b in range(1,7))
@cache
def lighter(n,o):
    H,B=sixty.tablet(9);old=new=0
    for d in range(1,(n-1)//5+1):
        b=S.bnd(n,d)
        hub=sixty.endcost(b,d,o,H,6)
        alt=sixty.endcost(b,d,o,B,6)+(0 if b<=8 else 12 if b<=10 else 56 if b<=12 else 113 if b<=16 else 138)
        if d>1:
            leaf=sixty.endcost(b,d,o,B,7)
            hub+=max(leaf,min(9,d-1)*((b-3)//4)*7)
            alt+=max(leaf,min(9,d-1)*min(leaf,((b-2)//5)*7))
            if d>=3:
                hub=max(hub,3*leaf)
                alt=max(alt,3*leaf)
        old+=hub+2*max(0,b-14)
        new+=min(alt,hub+2*max(0,b-14))
    return old-new
@cache
def lean9(n,t):
    v=[cover_two(n,9,9,t,j,6,9)for j in range(1,6)]
    v.extend(cover_two(n,9,9,t,j,8,8)for j in (3,4))
    for j in (5,6,7):
        a=8-j
        for b in range(2,5):
            v.append(b*star(n,t,9)-9*comb(b,2)+(j-b)*star(n,t,8-b)
                -(8-b)*(comb(j,2)-comb(b,2))+a*star(n,t,a)-a*a*(a+2*j-1)//2)
    return max(v)
@lru_cache(60000)
def fractions(n,o,z,a):
    saving=0
    for d in range(2,(n-1)//6+1):
        if d%2==0:
            v=(S.bnd(n,d)-3)//4
            h=sixty.capextra(n,d,o,z,a,2)
            # Midpoint and supplementary half-grid payments.
            saving+=max(0,h-9)+max(0,h-5)
            if d>=4:
                j=min(2,d//2-1)*h
                p=min(18,d)*v*3
                saving+=max(4*j,p)-max(3*j,p)
        if d%3==0:
            w=sixty.mand(n,d//3,o,z,a,3*d)
            saving+=max(0,2*w-12)
    return saving
@cache
def relaxed(n,t):
    v=[third9(n,t,5,b)for b in range(1,5)]
    v+=[two(n,t,6,6,j,9)for j in range(4)]
    v+=[two(n,t,6,7,j,9)for j in range(5)]
    v+=[two(n,t,7,7,j,9)for j in range(6)]
    return max(v)
@cache
def ledger(n):
    degree=sum((n-2+4-j)//5 for j in range(9))
    b=9*degree
    while (39*b)**2>n*(-64*b**2+(1000+585*degree)*b+1440*n):b-=1
    W=sum((q-4)//3 for d in range(1,(n-1)//6+1)
            for z in range(1,d+1) if (q:=1+(n-z)//d)>=7)+n//5
    r=sum(min(5,2+(n-1)//d-9)for d in range(2,(n-1)//8+1))
    extra=64*((n-1)//6)+16*((n-1)//12)+72*((n-1)//5)+offset(n)
    return 15*b+10*W+33*(n-2)+extra,r
def analyze(B,G,level,goal,dbg=False,near=None,force=False):
    assert B.N==B.M and B.K==B.U==B.V==B.H==9 and B.branch==1 and not B.through
    n=B.N;k=9
    assert 80<=n<=119
    if near is None:near=narrowed.inner_near
    X=Geometry(B,G,level);Y=Geometry(replace(B,branch=2),G,level)
    A=[near(X,i)for i in (1,2)]
    W=[0,A[0],sum(A)]
    rho=mosaic.bonus(X)
    if rho:rho+=k-1
    tag=gain(B);g=tag-k
    def grid(upper,L,W,x,y=0,clip=None,limited=False,preset=None,credit=0):
        if upper<=goal:return upper
        held=[] if preset is None else preset
        for i in range(7):
            allow=tuple((goal+x+sum(held)+1)*t-w-1+y for t,w in enumerate(W,1))
            vals=stepcosts(B,G,L,allow)
            if held:vals=[max(a,b)for a,b in zip(held,vals)]
            if vals==held:break
            held=vals
            if upper-sum(held)<=goal:break
        answer=upper-sum(held)
        if answer>goal and clip is not None:
            m,r=clip[:2]
            region=tariff.projected(n,n,G)
            if not region:return -1
            ex=63*k+46*m+17*r+27*J[0]+sixty.united_loss(n,10,10,9,G.hi,G.hz,min(X.A,X.T))
            if len(clip)>=4:
                ex=63*(k+r)+15*m+14*clip[2]+4*min(m,clip[3])+35*A[0]+sixty.united_loss(n,10,10,9,G.hi,G.hz,min(X.A,X.T))
                if len(clip)==5:ex-=8*max(0,A[0]-clip[4])
            if len(clip)==3:
                ex=63*(k+r)+m+35*A[0]+sixty.united_loss(n,10,10,9,G.hi,G.hz,min(X.A,X.T))
            cap=4*((region[0]+ex-tariff.baseline(B,10,63,held))//63+2)+1
            v=(cap+B.budget4())//4+1
            if dbg:print('tariff',answer-goal,v-goal)
            answer=min(answer,v)
        elif answer>goal and L==9:
            region=tariff.projected(n,n,G)
            if not region:return -1
            ex=48*(tag-x)-credit+20*W[1]+offset(n)+sixty.united_loss(n,9,9,9,G.hi,G.hz,min(X.A,X.T))
            ex-=midoff(n,G.hi,G.hz,min(X.A,X.T))+lighter(n,G.hi)+fractions(n,G.hi,G.hz,min(X.A,X.T))
            if limited:ex-=7*max(0,W[1]-slots9(n,8))
            cap=4*((region[0]+ex-tariff.baseline(B,9,48,held))//48+2)+1
            v=(cap+B.budget4())//4+1
            if dbg:print('lowprice',answer-goal,v-goal)
            answer=min(answer,v)
        return max(goal,answer)
    hard=min((heavy9(n,t)-rho+w)//t-g for t,w in enumerate(W,1))
    a=grid(hard,9,W,g)
    st=min((many(n,9,t,tag)-rho+w)//t for t,w in enumerate(W,1))
    b=grid(st,9,W,0,n-2)
    if b>goal:
        dx=max(0,tag-(n-2)-5)
        thin=min((many(n,9,t,tag,True)-rho+w)//t for t,w in enumerate(W,1))
        s1=grid(thin,9,W,0,n-2)
        if s1>goal:
            u=min((lean9(n,t)-rho+w-(n-2))//t for t,w in enumerate(W,1))
            # Either a member has size at most five, or all short
            # rows have size at least six and the extra gain applies.
            lesser=min((small5(n,t)-rho+w-(n-2))//t for t,w in enumerate(W,1))
            x6=tag-(n-2)-regularshort(n,6)
            assert x6>=0
            fall=max(grid(lesser,9,W,0,n-2),grid(u-x6,9,W,x6,n-2,credit=6*(n-2)))
            d5=max(0,tag-(n-2)-7)
            h5=min((cover_two(n,9,9,t,5,8,8)-rho+w-(n-2))//t-d5 for t,w in enumerate(W,1))
            fixed=grid(h5,9,W,d5,n-2)
            v=(n-2)//5
            small=grid(thin,9,W,tag-v,0)
            if dbg:print('sparse',fall-goal,fixed-goal,small-goal)
            s1=min(s1,max(fall,fixed,small))
        r=reserve9(X)
        y=min((split6(n,t)-rho+w-(n-2))//t-dx for t,w in enumerate(W,1))
        split=grid(y,9,W,dx,n-2)
        r6=reserve6(X)
        x=tag-r6
        z=min((overlap6(n,t)-rho+w-r6+5)//t-x for t,w in enumerate(W,1))
        def pay6(r,s=5):return max(10*(r-s),15*(r-s)-35)
        shared=grid(z,9,W,x,r6-5,credit=pay6(r6))
        if shared>goal:
            # A genuine 6-overlap admits the large-repetition argument.
            top6=9+2*((n-1)//6+1)
            m=min(r6,top6)
            fee=min((overlap6(n,t)-rho+w-m+5)//t-tag+m for t,w in enumerate(W,1))
            little=grid(fee,9,W,tag-m,m-5,credit=pay6(m))
            large=goal
            if top6<r6:
                def compulsory(t):
                    count=(r6-9+1)//2
                    C=6*star(n,t,9)-9*15+star(n,t,2)-12
                    if t==2:
                        s=lambda q:altstar(n,2,q,9)
                        first=star(n,2,9)
                        C=first+5*s(9)-9*15+s(2)-12
                        partial=max(first+(b-1)*s(9)-9*comb(b,2)+(6-b)*s(9-b)
                            -(9-b)*(15-comb(b,2))+2*s(2)-26 for b in range(1,6))
                    else:partial=partial6(n,t)
                    return max(partial,C+max(t,n-7-count+4*t))
                best=min((compulsory(t)+w-r6+5)//t-x for t,w in enumerate(W,1)if t>1)
                large=grid(best,9,W,x,r6-5,credit=pay6(r6))
            # Otherwise a 7-member itself is a common progression.
            y7=min(r+1,r6)
            direct=min((through7(n,t)-rho+w-y7+3)//t-tag+y7 for t,w in enumerate(W,1))
            direct=min(direct,(alt7(n)+W[1]-y7+3)//2-tag+y7)
            reg7=grid(direct,9,W,tag-y7,y7-3,credit=max(0,21*(y7-3)-48))
            if dbg:print('extra6',r6,y7,little-goal,large-goal,reg7-goal)
            shared=min(shared,max(little,large,reg7))
        split=max(split,shared)
        q=X.mid
        radius=2*q+1
        if q<n:
            # Upper bound on missing pivot cells in this central square.
            v=G.he if (X.A-q)*(X.T-q)>G.hz else G.he+G.hz
            for j in range(q+1,0,-1):
                if (q+1)**2-j*(j+1)//2>v:
                    radius-=j;break
        side=min(X.A,X.T);d=(n-1)//6;away=(n-side-q)//6
        high=r;loss=n
        if side>max(q+away,d,q) and (side-q)*(side-d)>G.hz:
            u=side-q;v=side-d
            loss=max(u+v-ceilroot(4*(u*v-G.hz)),G.hz//(side-q-away))
            r=min(r,max(radius,G.hi+loss+3))
            high=min(r,max(radius,G.hi+2,(G.hi+loss+2)//2+3))
        top=min(r,(n-1)//6+1)
        if loss<n:top=min(top,max(9,(G.hi+loss+10)//6+3))
        # If at least two rows miss P, both contain the entire AP hull
        # of the R labels. Small gcd gives pure-ray prices, and a larger
        # gcd gives a well-covered pair within the hull.
        D=(n-1)//9
        width=min(side-2*D,49-G.hi)
        if D<=29 and width>0:
            extra=2*(G.hi+G.hz//width)
            if extra<=n-7-high:
                top=9
        high=max(high,top)
        # Two singleton-contact witnesses, or a partial with >=2 contacts.
        gain7=strong7=0
        reach=max(d,q+away,q)
        if rho and side>reach and side>5:
            span=side-5
            if span*span>G.hz:
                central=G.hi+2*span-ceilroot(4*(span*span-G.hz))
                third=star(n,2,9)-star(n,2,8)-central-rho
                rawgap=third9(n,2,7,1)-max(third9(n,2,7,t)for t in range(2,6))
                for width0 in range(max(reach,6),side):
                    if 6*(width0+1)-9<=G.he:continue
                    u=side-width0;v=side-reach
                    if u*v<=G.hz:break
                    quota=G.hi+u+v-ceilroot(4*(u*v-G.hz))
                    if u*(v-u)>=G.hz:quota=G.hi+G.hz//u
                    alt=mosaic.exact(quota,min(n-1,width0+reach))
                    second=star(n,2,8)-star(n,2,7)-2-alt
                    # A six-term contact avoiding the endpoint p has at
                    # least two terms within distance q+(n-side-q)//3 of the pivot.
                    extension=q+(n-side-q)//3
                    more=0
                    if side>extension:
                        u=side-extension;v=side-q
                        if u*v>G.hz:
                            quota=G.hi+u+v-ceilroot(4*(u*v-G.hz))
                            if u*(v-u)>=G.hz:quota=G.hi+G.hz//u
                            more=star(n,2,8)-star(n,2,7)-mosaic.exact(quota,min(n-1,extension+q))
                    gain7=max(gain7,max(0,min(rawgap,third,second,more)))
                    if width0>=5+(n-1)//8:
                        strong7=max(0,min(rawgap,second,more))
                    break
        def common(y,large):
            x=tag-y
            if large==-1 and side>q:
                pad=G.hz//(side-q)
                span=G.hi+pad
                if 2*(n-G.hi-2*pad)>=n-1 and 2*(side-pad)>span:
                    if span<6:return goal
                    radius0=side-pad-(span-1)//5
                    j=min(y-1,radius0)
                    if radius0*j-(j*j)//4>G.he:return goal
            outer=large==-1 and y>q+1 and 5*(n-G.hi)>=3*(n-1) and 3*side>2*G.hi
            preset=None
            if outer and G.hi<6:return goal
            if outer:
                over=G.hi+(G.hi-1)//5
                def forced(step):
                    length=1+(n-1)//step
                    w=1+(over-1)//step
                    return sum(max(0,min(i,length-i+1)-w)for i in range(9,min(y,length+1)))
                preset=[0,0]+[forced(d0)for d0 in range(2,(n-1)//8+1)]
            def missed(t):
                if large==-1:
                    # All y labels were in the central interval, permitting
                    # an extra saving on the missed-P pair class.
                    cap=star(n,t,1)-7-rho
                    for rad in range(q+1):
                        subset=y-2*(q-rad)
                        if subset<3 or side<=rad:continue
                        if rad<6*((subset+1)//2-1):
                            cap=min(cap,G.hi+G.hz//(side-rad)-(6 if outer else 0))
                    return cap+rho
                if large==3:return max(t,n-7-y)
                if large==4:return max(t,n-7-y)
                if large==2:return min(n-7-y+4*t,max(t,n-side-y+loss+3))
                if large:return max(t,n-7-y+max(0,4*t-9))
                return star(n,t,1)-7
            z=min((through7(n,t)+missed(t)-y+2-rho+w-(gain7 if t==2 and large>0 and q<n else 0))//t-x for t,w in enumerate(W,1))
            # For large actual y' <= y the y-dependent raw upper and reserve
            # jointly attain their maximum at y for t>=2; omit t=1 there.
            if large>0:
                z=min((through7(n,t)+missed(t)-y+2-rho+w-(gain7 if t==2 and large>0 and q<n else 0))//t-x for t,w in enumerate(W,1) if t>=2)
            z=min(z,(alt7(n)+W[1]+(missed(2) if large!=-1 else star(n,2,1)-7)-y+2)//2-x)
            credit=max(0,21*(y-2)-48)
            value=grid(z,9,W,x,y-2,preset=preset,credit=credit)
            if value<=goal or large<=0 or q>=n or strong7<=gain7:return value
            t=2
            paid=(through7(n,t)+missed(t)-y+2-rho+W[1]-strong7)//t-x
            if grid(min(z,paid),9,W,x,y-2,credit=credit)>goal:return value
            initial=[0]*6+[min(9,2+(n-1)//step-9) for step in range(6,(n-1)//8+1)]
            return grid(z,9,W,x,y-2,preset=initial,credit=credit)
        joint=common(top,False)
        if q<n:
            for y in range(max(10,top+1),min(r,radius)+1):
                joint=max(joint,common(y,-1))
        elif r>top:
            joint=max(joint,common(r,False))
        middle=min(high,max(top,(G.hi+loss+6)//4+3)) if loss<n else high
        upper=min(high,max(middle,(G.hi+loss+2)//2+3)) if loss<n else high
        if top<middle:joint=max(joint,common(middle,1))
        if middle<upper:joint=max(joint,common(upper,4))
        if upper<high:joint=max(joint,common(high,3))
        if high<r:joint=max(joint,common(r,2))
        s2=max(split,joint)
        if dbg:print('tight',r,split-goal,joint-goal)
        if dbg:print('short split',s1-goal,s2-goal)
        b=min(b,max(s1,s2))
    if dbg:print('price',n,goal,W,'saving',rho,'heavy',hard-goal,a-goal,'short',st-goal,b-goal)
    if not dbg and not force and max(a,b)>goal:return INF,9,'stuck'
    J=[near(Y,i)for i in (1,2)]
    unit,r0=regularunits(n,n,k)
    if a>goal:
        light=min((light9(n,t)-rho+w)//t-g for t,w in enumerate(W,1))
        a2=grid(light,9,W,g)
        Z=[0]+list(accumulate(min(v,z+slots9(n,9-i))for i,(v,z)in enumerate(zip(A,J),1)))
        r=min(unit,r0+2)
        h2=min((heavy9(n,t)-rho+w)//t-g-unit+r for t,w in enumerate(Z,1))
        a3=grid(h2,10,Z,g+unit-r)
        if a3>goal:a3=min(a3,grid(h2+unit-r,9,Z,g,limited=True))
        if dbg:print('split',light-goal,a2-goal,'new',Z,h2-goal,a3-goal)
        a=min(a,max(a2,a3))
    m=max(gram(n,k)+n,9*((n-8)//7)+n+2)
    def cap(m,r,price,style=0,tail=None):
        r=min(m,unit,r)
        Z=[min(v,z+m-r)for v,z in zip(A,J)]
        if tail is not None:Z[0]=min(Z[0],tail)
        Z=[0]+list(accumulate(Z))
        raw=min((min(B.cost(t),price(t))-rho+w)//t-(unit-r)for t,w in enumerate(Z,1))
        v=grid(raw,10,Z,g+unit-r,clip=(m,r))
        if dbg:print('other',style,m,r,unit,Z,raw-goal,v-goal)
        return v
    def between(t):return max(cover_two(n,9,9,t,j,9,9)for j in (3,6))-t*g
    c=cap(m,r0+4,between,3)
    c=max(c,cap(n+1+4*((n-9)//7),r0+3,lambda t:cover_two(n,9,9,t,7,9,9)-t*g,7))
    tail=lantern.taillimit(X)
    c=max(c,cap(73,r0,lambda t:INF,20,tail))
    c=max(c,cap(gram(n,k)+n,r0+3,lambda t:lantern.third(B,t),21,tail))
    if max(a,c)>goal:
        faint=min((faint9(n,t)-rho+w)//t-g for t,w in enumerate(W,1))
        faint=min(faint,(altfaint(n)+W[1])//2-g)
        f=grid(faint,9,W,g)
        m2,F,r2,E=burden(n)
        z=grid(INF,10,W,g+unit-r2,clip=(m2,r2,F,E))
        if dbg:print('newest',f-goal,z-goal)
        if max(f,z)>goal:
            C=max([two(n,2,8,8,j,9)-rho for j in range(2,6)]+[two(n,2,8,8,1,9)-max(rho,130)])
            support=slots9(n,8)+n
            charge=grid((C+W[1])//2-g,9,W,g)
            alt=grid(INF,10,W,g+unit-r2,clip=(m2,r2,F,E,support))
            if dbg:print('sweep8',charge-goal,alt-goal)
            z=min(z,max(charge,alt))
        a=min(a,max(f,z));c=min(c,max(f,z))
    if max(a,c)>goal:
        raw=min((relaxed(n,t)-rho+w)//t-g for t,w in enumerate(W,1))
        f=grid(raw,9,W,g)
        z,r=ledger(n)
        val=grid(INF,10,W,g+unit-r,clip=(z,r,0))
        if dbg:print('relaxed',f-goal,val-goal)
        a=min(a,max(f,val));c=min(c,max(f,val))
    best=max((a,9,'hard'),(b,9,'short'),(c,9,'ranks'))
    if best[0]>goal:
        e=reservoir.independent(B,G,X,A,level,8)
        d=grid(e,9,W,0)
        if dbg:print('reservoir',e-goal,d-goal)
        return min(best,(d,9,'ext'))
    return best

def bridge(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    n=B.N
    if early is None:early=(B.budget4()+G.minimum(n))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(n))//3))//4)
    if G.hi==G.lo and G.la==G.ha and G.hi<n and (n-G.hi+1-G.la)%2:return early,0,'parity'
    if not level:return (B.cost(1),1,'coarse')
    ext=blade.skyline(B,G)
    if ext<=goal:return ext,9,'spacing'
    return analyze(B,G,level,goal,dbg,force=True)

def sweep(a,b=None,budget=120000):
    if b is None:b=a
    verifier.estimate=bridge
    start=perf_counter();bad=total=0
    for n in range(a,b+1):
        B=Thin(n,n,9,9,9,9,False,1,False)
        s,f=verifier.prove(B,maxboxes=budget)
        bad+=f is not None
        total+=s['boxes']
        print('FAIL' if f else 'PASS',n,s['boxes'],round(perf_counter()-start,2),dict(s),f,flush=True)
        if f:bridge(B,f[0],dbg=True)
    print('Sweep',a,b,bad,total,round(perf_counter()-start,2),flush=True)
    return bad
if __name__=='__main__':
    if sweep(*[int(x)for x in sys.argv if x.isdigit()]):sys.exit(2)
