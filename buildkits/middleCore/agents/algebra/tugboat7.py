"""Private price 24, synchronized with arithmetic grid projections."""
from harvest7 import *
import gapfee7,weldlight7
def aggregate(X,n,i,c,rho,raw,goal,g,held,t,u,dbg,extra):
    s=held[2];r=held[3]
    G=X.G
    exact=(G.lo==G.hi and X.A+X.T==n-G.hi+1 and min(X.A,X.T)>0 and G.hi<=60)
    A=max(0,nr.S.m(n)-G.D//4+3)
    def project(low,high,p):
        if not exact:return deepchannel.projected7(X,6,(s+high,r+p-low))
        return jointgrid(n,6,X.B.H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,
            (tuple(held),low,high,p,(0,1,7,14,5,3)[i]))
    pair=min(raw,(c-rho+u)//2)-goal-g-sum(held)-1
    if pair>256 or t-s>256:return False
    def block(low,high,p):
        while high>=low and p>=low:
            high=min(high,p)
            x=min(u,project(low,high,p))
            rr=min(raw,bay.rowprice(X.B,X.G,x)) if i==0 else newraw(X.B,X.G,x,i,raw)
            q=min(rr,(c-rho+x)//2)-goal-g-sum(held)-1
            if q>=low:
                minimum=held[:]
                minimum[2]+=low
                if extra(minimum,x,rr):return True
            if dbg:print('block',s,r,low,high,p,'cap',x,rr,'res',q)
            if q>=p:
                if low==high:return False
                mid=(low+high)//2
                return block(low,mid,p) and block(mid+1,high,p)
            p=q
        return True
    return block(0,t-s,pair)

def survival(B,G,goal,level=2,limit=8,dbg=False):
    prev=previous(B,G,goal,level,limit,dbg)
    if prev<=goal or B.K!=7 or B.branch!=1:return prev
    n=B.N;h=B.H;X=Geometry(B,G,level)
    assert n==B.M and h==B.V and not B.through and n<121
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    U=X.near(1)
    local=weldlight7.payment(B,X)
    A=max(0,nr.S.m(n)-G.D//4+3)
    U8=nr.inward(n,7,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T)
    unrestricted=bay.rowprice(B,G,U,dbg)
    reg=tariff.projected(n,n,G)
    if not reg:return -1
    def ok(c,g,u,m=None,d=0,gate=True):
        reserve=gain(B)-g
        R=c-rho
        if h>7:R=min(R,h*(n-2)-comb(h,2)+trellis.direct(n,2,7,10)[h])
        def test(held,x,y,r):
            if min(r,(c-rho+x)//2)<=goal+g+sum(held):return True
            for q in (24,23,21,32):
                extra=(q-15)*x
                if q==32:
                    extra=(11*R+23*x)//2
                    if m is not None:extra=min(extra,11*x+11*m+6*d,11*y+17*(m+d))
                fee=local if q==24 else gapfee7.charge(n,h,q) if q==23 else cutrate(n,q)
                full=reg[0]+extra+q*reserve+fee-private
                base=tariff.baseline(B,7,q,held)
                score=(4*((full-base)//q+2)+1+B.budget4())//4+1
                if score<=goal:return True
            return False
        held=[]
        for _ in range(7):
            if test(held,u,U8,raw):return True
            need=goal+sum(held)+g+1
            z=pinecone.stepcosts(B,G,7,[need-1,2*need-u-1])
            if held:z=[max(a,b)for a,b in zip(z,held)]
            if z==held:break
            held=z
        if test(held,u,U8,raw):return True
        if not gate or len(held)<3:return False
        lim=parityrows.maxlong((n+1)//2,7)
        s=held[2]
        t=min(lim,s+min(raw,(c-rho+u)//2)-goal-g-sum(held)-1)
        # Losses above t already close by the direct charge.
        trials=0
        while t>=s:
            adj=held[:]
            M0=t
            x=min(u,projected7(X,6,M0))
            y=U8 if m is None else min(U8,projected7(X,7,M0))
            rr=min(raw,bay.rowprice(B,G,x)) if i==0 and x<u else newraw(B,G,x,i,raw)
            def compare(expected):
                cur=expected
                for _ in range(5):
                    if test(cur,x,y,rr):return True
                    need=goal+sum(cur)+g+1
                    z=pinecone.stepcosts(B,G,7,[need-1,2*need-x-1])
                    z=[max(a,b)for a,b in zip(z,cur)]
                    if z==cur:return False
                    cur=z
                return test(cur,x,y,rr)
            if compare(held):return True
            adj[2]=t
            if not compare(adj):
                def supplement(minimum,cap,before):
                    current=minimum
                    for _ in range(4):
                        if test(current,cap,y,before):return True
                        need=goal+sum(current)+g+1
                        z=pinecone.stepcosts(B,G,7,[need-1,2*need-cap-1])
                        z=[max(v,w)for v,w in zip(z,current)]
                        if z==current:return False
                        current=z
                    return test(current,cap,y,before)
                if len(held)>3 and aggregate(X,n,i,c,rho,rr,goal,g,held,t,x,dbg,supplement):return True
                if dbg:print('wet',c,g,u,'raw',raw,'bounds',s,t,x,y,rr,goal)
                return False
            low=s;high=t
            while low<high:
                mid=(low+high)//2
                adj[2]=mid
                if compare(adj):high=mid
                else:low=mid+1
            t=high-1
            trials+=1
            if trials>24 and t>=s:return False
        return True
    for i,c,g,fives in windward.alternatives(B,X):
        raw=newraw(B,G,U,i,unrestricted)
        discount,private=savings(n,h,i,gain(B)-g)
        if fives:private=max(private,4*max(0,gain(B)-g-reg5(n)))
        c-=discount
        if ok(c,g,U):continue
        if i==3 and ok(adjusted(B,g),g,U):continue
        low=7;high=min(n-6,geom6(B,X))
        while low<high:
            mid=(low+high)//2
            if ok(missing(B,G,X,mid,rho),g,U,gate=False):high=mid
            else:low=mid+1
        M=high
        cheap=min(U,reduced(B,G,X,M))
        if ok(virtual(n,h),g,U):cheap=min(cheap,limited(B,G,X,M))
        if ok(c,g,cheap) or (i==3 and ok(adjusted(B,g),g,cheap)):continue
        partial=clipped7(n,h,bool(i))
        if h==7:
            cap=grain.clipped(n,min(X.A,X.T),G.hi,G.hz,bool(i))
            bridge=n-14-bilge.priced_interval(n,X.A,X.T,G.he,G.hz,G.hi,X.mid)
            partial=min(partial,cap)
            if bridge>0:partial-=max(0,bridge+3-rho)
        if not ok(partial,g,cheap):
            if dbg:print("shoalmap witness",i,c,g,cheap,partial,raw,goal)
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
