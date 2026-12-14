import multigrid70 as mg66
import jetpay63 as union63
import jetpay61 as jet, jetpay62 as side62
import lattice58,lattice59,lattice60
from ripple48 import *
import cloud56
from pathlib import Path
@cache
def fare():
 tab={}
 for row in Path(__file__).with_name('tab51.log').read_text().splitlines():
    n,t,h,*arr=map(int,row.split())
    assert arr[0]==0 and len(arr)==11
    tab[n,t,h]=arr
 return tab
def price(n,t,h):
 return fare()[n,t,h]
@cache
def order(n,t,h,P,W):
 # P other common points, W the width of both difference lists
 F=price(n,t,h)
 return P*F[3]-3*P*(P+1)//2+W*F[W]-W*W*(W+1+2*P)//2
@cache
def bands51(B,t):
 n=B.N;h=B.H
 if B.branch==2:return order(n,t,h,2 if B.pair else 0,1 if B.pair else 3)
 # If no pair or triple, two fours intersect in 2 (including c).
 # ≥1 triple/smaller: first-hit list over the tiny row has ≤2 roots apart from c.
 F=price(n,t,h)
 return max(order(n,t,h,1,2),2*F[3]-9)
def fern(B,G,X,goal,dbg,scarce=False):
 n=B.N;k=B.K;h=B.H;o=G.hi;z=G.hz;L=B.lower()
 if h<=4 or k!=4 or z>n*n//5 or o>=n//2:return False
 U=Improved(n,n,k,k,h,h,True)
 Y=Geometry(U,G,2)
 nr=[Y.near(i)for i in range(1,(h-2)//3+1)]
 s1=star(n,1,h)
 adj=min((bands51(B,t)+sum(nr[:t-1]))//t for t in (1,2))
 if B.branch==1:
    if not scarce:
        if not (fern(B,G,X,goal,dbg,True) and fern(B,G,X,goal,dbg,2)):
            a=min(X.A,X.T)
            loss=dart3.loss(n,L,h)
            target=goal+gain(B)-1
            if cloud45.cross(n,L,o,z,G.he,a)>target+loss and cloud56.cross(n,L,o,z,G.he,a)>target:return False
        # pair covering c,c' or two triples through c,c'. 
        adj=min((price(n,t,h)[3]-3+price(n,t,h)[1]-2+sum(nr[:t-1]))//t for t in (1,2))
    else:
        if scarce==2:adj=min((2*price(n,t,h)[3]-9+sum(nr[:t-1]))//t for t in (1,2))
        adj=min(adj,min((mixed.avoided(B,t)+t*gain(B)+sum(nr[:t-1]))//t for t in (1,2)))
 if h>=6:adj=min(adj,min(tilt.pocket(U,G,t,nr,o,True)for t in range(2,min(3,h-2)+1)))
 # pay all crooked members through c, including possible triples or fours
 bonus=n-2 if B.branch==1 else n-2*h if B.pair else 0
 if scarce:bonus=gain(B)-int(scarce==2)
 q=goal+bonus
 H=4 if scarce else 3 if B.branch==1 else 4 if B.pair else 5
 fee=s1 if H==3 else price(n,1,H)[h]
 ask=adj+s1-q
 if adj+fee<=q:return True
 a=min(X.A,X.T)
 e=G.he
 cap1=bands51(B,1);cap2=bands51(B,2)
 if B.branch==1 and not scarce:
    cap1=price(n,1,h)[3]-3+price(n,1,h)[1]-2
    cap2=price(n,2,h)[3]-3+price(n,2,h)[1]-2
 if scarce==2:cap1,cap2=(2*price(n,t,h)[3]-9 for t in (1,2))
 adj0=adj
 F0=price(n,1,H) if H>=4 else [star(n,1,i) for i in range(h+1)]
 F1=price(n,1,h);F2=price(n,2,h)
 Yoff=6 if scarce==2 else 9 if B.branch==2 and not B.pair else 7
 Q=((n+1)**2-G.minimum(n))//4
 @cache
 def relief(u):
    return min((mg66.net(n,u,h,tp,tuple(F0[:h+1]),tuple(Fq),Yoff,Q)+offcap)//tp for tp,Fq,offcap in ((1,F1,cap1),(2,F2,cap2+sum(nr[:1]))))
 mid=a>=h-1 and (a-h+2)**2>z and e<h*(h-1)//2
 for t in range(max(1,a-h+2 if mid else 1),(n+1)//2+1):
    adj=adj0;ask=adj+s1-q
    loss0=loss=reach24.cost(n,L,h,t-1,a-1,max(0,a-isqrt(z)),e,ask)
    if loss+q>=adj+fee:continue
    f=caphit(n,h,t-1,a,z,e)
    if f>=n:continue
    loss=max(loss,dart3.price(n,L,h,t-1,f))
    if loss+q>=adj+fee:continue
    off,on=jet.forced(n,o,a,t-1,z,e)
    adj=min(adj0,cap1-jet.middle(n,price(n,1,h),1,off),(cap2+sum(nr[:1])-jet.middle(n,price(n,2,h),2,off))//2)
    ask=adj+s1-q
    if loss+q>=adj+fee:continue
    ctr=pebble19.central(n,t,a,z,o,e)
    if t>o:
        F=price(n,1,H) if H>=4 else [star(n,1,i) for i in range(h+1)]
        ctr=max(ctr,lattice60.reserve(n,a),s1-fee+jet.column(n,h,F,1,on))
        if loss+ctr<ask:ctr=max(ctr,lattice60.anchor(n,t-1,a,o,z,h))

    if loss+ctr>=ask:continue
    joint=shortpay(n,L,h,t-1,o,z,f)
    if joint>=ask:continue
    lat=lattice58.gain(n,L,h,t-1,f)
    if lat>=ask or lattice58.joint(n,L,h,t-1,f,o,z,ask):continue
    if lattice59.joint59(n,L,h,t-1,f,o,z,ask,dbg):continue
    if side62.sides(n,h,t-1,o,a,z,e,price(n,1,H) if H>=4 else [star(n,1,i) for i in range(h+1)],price(n,1,h),price(n,2,h),(cap1,cap2+sum(nr[:1])),adj0,q+loss,dbg):continue
    if union63.bound(n,o,a,z,e,tuple(price(n,1,H)[:h+1] if H>=4 else [star(n,1,i) for i in range(h+1)]),tuple(price(n,1,h)),tuple(price(n,2,h)),cap1,cap2+sum(nr[:1]),t-1,dbg)<=q+loss:continue
    if relief(L)<=q or relief(h)<=q+loss0:continue
    if dbg:print("cost66",n,h,H,Yoff,relief(L)-q,relief(h)-q-loss0,"Q",Q,"loss",loss0)
    if t<=o:
       if dbg: print('exterior',n,h,t,'lat',lat,'ask',ask,adj,fee,q,loss,adj+fee-q-loss)
       return False
    d=t-o
    if mid:d=max(d,a-h+2)
    short=0
    for u in range(min(n-o-1,z//d)+1):
        w=min(o+u,h)
        rest=z-u*d
        rv=star(n,1,w)+rest
        free=star(n,1,o+u)+rest
        E=(n-1)//6 if H>=5 else pebble19.crooked(n,t,o+u,rest)+(n-2 if H==3 else 0)
        pay=min(rv,(free+E)//2)
        short=max(short,pay+adj-q-loss)
    if short>0:
       if dbg:print('fern57',n,h,t,'lat',lat,'adj',adj,'fee',fee,'q',q,'loss',loss,'joint',joint,'ctr',ctr,'need',ask,'short',min(short,ask-joint,adj+fee-q-loss),flush=True)
       return False
 return True

last51=gates
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 v=last51(B,G,limit,level,refined,dbg,early)
 n,k,h=B.N,B.K,B.H
 goal=(B.budget4()+G.minimum(n))//4
 if not level or v[0]<=goal or G.hi!=G.lo or k!=4:return v
 if G.hz-G.lz>32 or G.he-G.le>32:return v
 X=Geometry(B,G,level)
 a=min(X.A,X.T);L=B.lower()
 if h>k and fern(B,G,X,goal,dbg):return goal,1,'fern'
 loss=dart3.loss(n,L,h)
 lb=max(0,loss-dart3.long((n+1)//2,L)+dart3.long((n+1)//2,h))
 rawcost=star(n,1,h)+star(n-1,1,3)+n-4
 bonus=gain(B)-1 if B.branch==1 and rawcost<=goal+loss else 0
 if cloud56.cross(n,L,G.hi,G.hz,G.he,a)<=goal+lb+bonus:return goal,0,'cloud56'
 return v
step16.gates=gates
import apex9
if not __debug__:raise RuntimeError
def sweep(n,k,pairs):
    import time
    start=time.monotonic()
    assert 60<=n<=119 and k in (4,5,6,9)
    bad=0;count=0
    for x in pairs:
        h,j=divmod(x,10)
        assert k<=h<=14 and 1<=j<=3
        B=march.Slender(n,n,k,k,h,h,False,min(2,j),j==3)
        verifier.estimate=gates if k<=6 else apex9.bridge if j==1 else apex9.prism.check
        s,f=verifier.prove(B,maxboxes=60000)
        if f is None:print('PASS',n,n,k,h,h,j,s['boxes'],round(time.monotonic()-start,3),dict(s),flush=True)
        else:
            bad+=1
            print('FAIL',n,k,h,j,s['boxes'],f,flush=True)
        count+=1
    print('Sweep',n,n,k,10,count-bad,count,bad,round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':
 n,k,*p=[int(v)for v in sys.argv if v.isdigit()]
 sweep(n,k,p or [10*h+j for h in range(k if k<9 else 10,11)for j in [1,2,3]])








