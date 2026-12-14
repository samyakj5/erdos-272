"""Price 48 on rows of size at least nine, with separate eight-row counts."""
from spindle import *
import sixty,tariff,lantern
from sharper import loss
from ranker import actual,regularunits
from sixty import mand,capextra,endcost
import spectrum,spindle
spindle.install()

@cache
def table9():
    q=48;l=7
    H=[0]*l;B=[0]*l
    for a in range(1,l-1):H[a]=loss(l+1,-a,0)
    assert loss(l+1,1-l,0)==1
    H[1]=max(H[1],4)
    cases=[]
    for L in range(l,S.MAX-1):
        if 2*S.shifted(L)>=q:continue
        for a in range(1,L-1):
            mx=max(0,loss(L,-a,0)+1+q-L*L+(0 if L==l else L//2))
            if mx:
                assert a<=l-2
                B[a]=max(B[a],mx)
                H[a]=max(H[a],mx)
            for b in range(a,2*L+1):
                for z in [-b,L+1+b]:
                    if z==-a:continue
                    t=max(0,q-L*L+sum(loss(L,-a,z)))
                    if t:
                        assert a<=l-2
                        cases.append((a,b,t))
    for a,b,t in sorted(cases,reverse=True):
        if b>l-2:H[a]=max(H[a],t)
        else:H[a]=max(H[a],(t+1)//2 if a==b else t-H[b])
    for a in range(l-3,0,-1):
        B[a]=max(B[a],B[a+1])
        H[a]=max(H[a],H[a+1])
    assert all(H[a]+(H[b] if b<=l-2 else 0)>=t for a,b,t in cases)
    return H,B

@lru_cache(60000)
def fee9(n,V,o,z,s):
    l=7;H,B=table9();total=0
    for d in range(1,(n-1)//(l-2)+1):
        b=S.bnd(n,d);v=(b-3)//(l-3)
        hub=endcost(b,d,o,H,l-1)
        if d>=2:
            leaf=endcost(b,d,o,B,l)
            hub+=max(leaf,min(V,d-1)*v*B[1])
            if d>=3:hub=max(hub,3*leaf)
        total+=hub+2*max(0,b-2*l)
        if d%2==0:
            if (l-1)*d<n:
                half=capextra(n,d,o,z,s,2)
                total+=8*half+16
                if d>=4:total+=max(min(2,d//2-1)*4*half,min(2*V,d)*v*3)
            total+=2*max(0,S.bnd(n,d//2)-14)
        if d%3==0 and (l-1)*d<n:
            total+=6*mand(n,d//3,o,z,s,3*d)
    return total

def reserve9(B,given):
    if B.branch==2:return 48*tariff.reserve(B)
    n=B.N
    unit,reg=regularunits(n,n,8)
    rr=unit+gain(B)-8-given
    assert 0<=rr<=reg+3
    opts=[]
    for mode in (2,6):
        m,extra=actual(n,8,B.H,mode)
        if mode==2 and B.H>8:m=min(m,n-8+B.V*((n-2)//6))
        if reg+extra<rr:continue
        if rr<=reg and m>reg+extra and extra>0:
            m=min(m,B.V if B.H>8 else max(B.V,57))
        opts.append(48*(8+rr)+28*max(m-rr,0))
    assert opts
    return max(opts)

def allowance(B,X,given):
    G=X.G;n=B.M
    region=tariff.projected(n,n,G)
    if not region:return -INF
    fee=fee9(n,B.V,G.hi,G.hz,min(X.A,X.T))
    per=20*X.near(1)
    if B.branch==1:
        Y=Geometry(replace(B,branch=2),G,2)
        per=14*Y.near(1)+6*X.near(1)
    return region[0]+fee+per+reserve9(B,given)

def enhanced(B,G,goal,level=2,limit=8,dbg=False,lo=0,raw=INF):
    assert B.K==B.U==8 and B.N==B.M and not B.through
    restore=Geometry.near
    original=ar.subtract
    def price(B,X,L,W,prev,given,goal,dbg=False):
        prev=min(prev,raw-given)
        if L!=9 or prev<=goal:return original(B,X,L,W,prev,given,goal,dbg)
        gross=allowance(B,X,given)
        held=[]
        for i in range(4):
            cap=4*((gross-tariff.baseline(B,L,48,held))//48+2)+1
            u=(cap+B.budget4())//4+1
            if dbg:print('price48',i,'U',u-goal,'raw',gross,'grid',sum(held),'reserve',reserve9(B,given))
            if u<=goal:return goal
            if i==3:break
            allow=[(goal+given+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L,allow)
            vals[2]=max(vals[2],lo)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
        return min(u,max(goal,prev-sum(held)))
    def project(B,L,allow):
        vals=stepcosts(B,G,L,allow)
        if L<=9:vals[2]=max(vals[2],lo)
        return sum(vals)
    ar.gridloss=project;ar.subtract=price
    try:return lantern.powerful(B,G,goal,level,limit,dbg)
    finally:ar.gridloss=cv.gridloss;ar.subtract=original;Geometry.near=restore

def test(B,G,goal,level=2,limit=8,dbg=False):
    prev=Geometry.near
    Geometry.near=nr.inner_near
    try:return enhanced(B,G,goal,level,limit,dbg)
    finally:Geometry.near=prev

def approved(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=spectrum.check(B,G,limit,level,refined,dbg,early)
    if not level or B.K!=8:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    if old[0]<=goal:return old
    ans=test(B,G,goal,level,limit,dbg)
    return min(old,(ans[0],48,'spruce'))

verifier.estimate=approved
if __name__=='__main__':
    if '--audit' in sys.argv:
        import audit48
        audit48.checks()
        print(table9())
    elif march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()]):raise SystemExit(2)
