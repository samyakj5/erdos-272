"""Support blocks, constant-size Gram rank and clipped thresholds for k=7."""
from hightide import *
from hightide import stitch_prev as previous
@cache
def cutrate(n,q):
    table={21:[0,0,0,0,0,0,0,0,4,12,15,23,30,40,51,58,68,76,80,88,92,98,106,109,111,111],
        32:[0,0,0,0,0,0,0,0,4,12,19,26,34,43,55,76,88,94,110,124,130,150,150,156,162,169,169,172,172,173,173,173,173,173]}[q]
    return sum(table[min((n-1)//g+1,len(table)-1)] for g in range(1,n))
@cache
def fullside(n,K,m):
    values=trellis.direct(n,2,K,10)
    one=max(towline.direction(n,2,K,10,x)[m]for x in range(n))
    return max(0,values[m]+m*(K-4)-one)
@cache
def gram7(n,h):
    # After deleting all support blocks of length at least three.
    if h>7:return h*((n-2)//5)
    return max(7*i+120*(n-3*i)//(121-n+3*i) for i in range(n//3+1))
@cache
def clipped7(n,h,short):
    k=7
    d=min(h,9)-4
    rate=towline.direct(n,2,d+4,10)
    assert all(b>=a-d for a,b in zip(rate,rate[1:]))
    C=lambda q:q*(n-2)-comb(q,2)+rate[q]
    first=h*(n-2)-comb(h,2)+trellis.direct(n,2,7,10)[h]
    r=k-int(h>k)
    def hit(b):
        if not b:return 0
        return first+(b-1)*C(r)-r*comb(b,2)
    def prod(j,a,b):
        return min(a*C(b)-b*(a*j+comb(a,2)), b*C(a)-a*(b*j+comb(b,2)))
    opts=[]
    for j in range(3,6):
        for u,w in ([(6,7),(7,6)]if short else [(7,7)]):
            for b in range(int(u<7 or h>7 or not short),j):
                v=hit(b)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))
                v+=prod(j,u-j,k-j)
                if h==7 and u==7:v-=fullside(n,k,k-j)
                opts.append(v)
    for j in range(1,5):
        a=k-1-j
        opts.append(hit(j)+prod(j,a,a)+2*(C(1)-6)-(fullside(n,k,a) if h==7 else 0))
    return min(meeting(n,k,h,2),max(opts)+d-3)
def survival(B,G,goal,level=2,limit=8,dbg=False):
    prev=previous(B,G,goal,level,limit,dbg)
    if prev<=goal or B.K!=7 or B.branch!=1:return prev
    n=B.N;h=B.H;X=Geometry(B,G,level)
    assert n==B.M and h==B.V and not B.through and n<121
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    U=X.near(1)
    A=max(0,nr.S.m(n)-G.D//4+3)
    U8=nr.inward(n,7,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T)
    raw=bay.rowprice(B,G,U,dbg)
    reg=tariff.projected(n,n,G)
    if not reg:return -1
    def ok(c,g,u,m=None,d=0):
        v=min(raw,(c-rho+u)//2)-g
        held=[]
        reserve=gain(B)-g
        for i in range(7):
            if v<=goal+sum(held):return True
            need=goal+sum(held)+g+1
            q=21
            full=reg[0]+6*u+q*reserve+cutrate(n,q)
            base=tariff.baseline(B,7,q,held)
            score=(4*((full-base)//q+2)+1+B.budget4())//4+1
            if score<=goal:return True
            R=c-rho
            if h>7:R=min(R,h*(n-2)-comb(h,2)+trellis.direct(n,2,7,10)[h])
            q=32
            extra=(11*R+23*u)//2
            if m is not None:
                extra=min(extra,11*u+11*m+6*d,11*U8+17*(m+d))
            full=reg[0]+extra+q*reserve+cutrate(n,q)
            base=tariff.baseline(B,7,q,held)
            score=(4*((full-base)//q+2)+1+B.budget4())//4+1
            if score<=goal:return True
            z=pinecone.stepcosts(B,G,7,[need-1,2*need-u-1])
            if held:z=[max(a,b)for a,b in zip(z,held)]
            if z==held:break
            held=z
        if dbg:print('uneasy',c,g,u,v-goal-sum(held),'private',None if m is None else (m,d,score-goal))
        return v<=goal+sum(held)
    for i,(c,g)in enumerate(alternative(B,X)):
        if ok(c,g,U):continue
        low=7;high=min(n-6,geom6(B,X))
        while low<high:
            mid=(low+high)//2
            if ok(missing(B,G,X,mid,rho),g,U):high=mid
            else:low=mid+1
        M=high
        cheap=min(U,reduced(B,G,X,M))
        if ok(virtual(n,h),g,U):cheap=min(cheap,limited(B,G,X,M))
        if ok(c,g,cheap):continue
        partial=clipped7(n,h,bool(i))
        if not ok(partial,g,cheap):
            if dbg:print("redtide witness",i,c,g,cheap,partial,raw,goal)
            return prev
        reps=gram7(n,h)
        surplus=min(n-2,max(36,2*M+4))if h==7 else M-1
        u=min(cheap,U8+reps+surplus)
        if ok(c,g,u,reps,surplus):continue
        if h>7:
            val=(c-rho+min(cheap,U8+hasroot(n)+M-1))//2-g
            held=0
            for _ in range(7):
                if val<=goal+held:break
                need=goal+g+held+1
                x=sum(pinecone.stepcosts(B,G,7,[need-1,2*need-cheap-1]))
                if x<=held:break
                held=x
            if val<=goal+held:continue
        if h==7 and ok(expanded(n,7,h,2),g,cheap):
            if ok(c,g,min(cheap,U8+reduced_count(n,h,M)),43,surplus):continue
        return prev
    return goal

stitch.price=survival
