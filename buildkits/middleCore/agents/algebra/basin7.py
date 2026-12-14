"""Consult rich and sparse short-family alternatives before expensive regular projection."""
from wild7 import *
import vessel6
from functools import lru_cache
origin_f=tm.filtered.__wrapped__
@lru_cache(1800)
def common(n,a,t,z,e,q,m2,m3):
    o=n+1-a-t
    assert 0<=o<=60 and 42<=n<=79 and a>0 and t>0
    old=tm.native;tm.native=vessel6.native
    try:return origin_f(n,6,a,t,o,z,q,m2,m3,7,7,e)
    finally:tm.native=old
@lru_cache(50000)
def reef(n,A,o,z,e,w,q,a,t,m2,m3):
    if min(a,t)<1 or not 0<=n+1-a-t<=60:return INF
    old=tm.filtered
    tm.filtered=lambda *args:common(n,a,t,z,e,min(q,n),m2,m3)
    try:return cyclone7.jointgrid.__wrapped__(n,6,7,A,o,z,e,w,q,a,t,(m2,m3))
    finally:tm.filtered=old

import harvest7
oldfilter=harvest7.harvestnative7.filtered
@lru_cache(40000)
def lowered(n,A,o,z,e,w,q,a,t,held,p,short):
    outer=n+1-a-t
    if min(a,t)<1 or not 0<=outer<=60 or a*t<=z+e:return INF
    def override(n,a,t,o,z,e,q,h,*rest):
        return oldfilter(n,a,t,outer,z,e,q,h,*rest)
    harvest7.harvestnative7.filtered=override
    try:return harvest7.jointgrid.__wrapped__(n,6,7,A,o,z,e,w,q,a,t,(held,0,p,p,short))
    finally:harvest7.harvestnative7.filtered=oldfilter

def fast(B,G,goal,level=2,dbg=False):
    n=B.N;h=7
    assert B.N==B.M and 42<=n<=79 and B.K==B.H==h and B.branch==1
    X=Geometry(B,G,level)
    reg=tariff.projected(n,n,G)
    if not reg:return True
    rho=lantern.bounty(X)
    if rho>0:rho+=3
    W=X.near(1)
    A=max(0,nr.S.m(n)-G.D//4+3)
    old=bay.rowprice(B,G,W)
    def project(x,y):
        return reef(n,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,x,y)
    U=INF
    def test(i,c,g,pr):
        nonlocal W,U
        raw=newraw(B,G,W,i,old)
        if min(raw,(c-rho+W)//2)<=goal+g:return True
        if i==3:c=min(c,adjusted(B,g))
        partial=clipped7(n,h,bool(i))
        cap=grain.clipped(n,min(X.A,X.T),G.hi,G.hz,bool(i))
        bridge=n-14-bilge.priced_interval(n,X.A,X.T,G.he,G.hz,G.hi,X.mid)
        partial=min(partial,cap)
        if bridge>0:partial-=max(0,bridge+3-rho)
        partial=min(c,partial)
        reserve=gain(B)-g
        def tryprice(q,extra,fee,held):
            v=reg[0]+extra+q*reserve+fee-pr-tariff.baseline(B,7,q,held)
            return (4*(v//q+2)+1+B.budget4())//4+1<=goal
        held=[0,0,0,0]+[0]*((n-1)//6-3)
        w=W
        sparse=False
        for j in range(10):
            target=goal+g+sum(held)
            if min(raw,(c-rho+w)//2)<=target:return True
            if sparse and (partial-rho+w)//2<=target:return True
            if tryprice(24,9*w,weldlight7.payment(B,X),held):return True
            if tryprice(23,8*w,gapfee7.charge(n,h,23),held):return True
            if tryprice(21,6*w,cutrate(n,21),held):return True
            z=pinecone.stepcosts(B,G,7,[target,2*target+1-w])
            z=[max(x,y)for x,y in zip(z,held)]
            if z!=held:held=z;continue
            if not sparse:
                m=gram7(n,7);d=n-2
                if U==INF:U=nr.inward(n,7,h,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T)
                u=min(w,U+m+d)
                sparse= (c-rho+u)//2<=target or tryprice(32,min(11*u+11*m+6*d,11*U+17*(m+d)),cutrate(n,32),held)
                if sparse and (partial-rho+w)//2<=target:return True
            if dbg:print('reef',i,c,partial,g,sparse,raw,w,target,held)
            v=(partial if sparse else c)-rho
            p=(v+w)//2-target-1
            assert p>=0
            if j==0 or W==w:
                if W>0:
                    W=min(W,project(10000,10000))
                    if W<w:w=W;continue
            if p>105:return False
            up=lambda x:((x+7)//8)*8
            q=project(up(held[2]+p),up(held[3]+p))
            if q>=w:
                if p>32 or G.hz-G.lz+G.he-G.le+G.hi-G.lo+G.ha-G.la>10:return False
                short=(0,1,7,14,5,3)[i]
                q=lowered(n,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,tuple(held),(p+3)//4*4,short)
                if q>=w:return False
            w=q
        return False
    for i,c,g,fives in windward.alternatives(B,X):
        discount,pr=savings(n,h,i,gain(B)-g)
        if fives:pr=max(pr,4*max(0,gain(B)-g-reg5(n)))
        if not test(i,c-discount,g,pr):return False
    return True

oldprice=stitch.price
def price(B,G,goal,level=2,limit=8,dbg=False):
    if B.K==B.H==7 and B.branch==1:
        if fast(B,G,goal,level,dbg):return goal
        if G.hi>G.lo or G.ha>G.la or G.hz>G.lz or G.he>G.le:return INF
    return oldprice(B,G,goal,level,limit,dbg)
stitch.price=price
older=verifier.estimate
calls=0;started=perf_counter()
def test(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    global calls
    calls+=1
    if calls%1000==0 and '--progress' in sys.argv:print('Basin',calls,G,round(perf_counter()-started,3),flush=True)
    if B.K==B.H==7 and B.branch==1:
        d=(B.N+1)**2-4*floor7(B.N)
        if G.D>=d:return (B.budget4()+d)//4,0,'horizon'
    return older(B,G,limit,level,refined,dbg,early)
verifier.estimate=test
