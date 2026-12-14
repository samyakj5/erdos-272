from probe44 import *
import dart3, cloud45, pebble19
from corrtest import gain
from math import comb
from small_center import pr,budget
import lower,step16,reach24,flank
baseGate=gates
@cache
def raw(n,k):
 return budget(n)-1-sum(((2+(n-1)//d)**2//4-3) for d in range(2,(n-1)//2+1))+lower.regloss(n,n,k)
@cache
def edge(n,k,h,r):
 return min(dart2.hit(n,k,h,c) for c in range(min((n+1)//2,r)))
@lru_cache(200000)
def shortfield(n,c,o,z,lo,hi,e):
 if lo>hi or lo<=c or (lo+1-o)*(n-hi-o)<=0:return 10**9
 # pick a B intersecting each crooked through c via guaranteed ordinary interval
 q=isqrt(e)
 if lo+q>hi-q:return 10**9
 charges=[(n-2)-x for x in tether9.rates(n,c,o,z,1)]
 front=[0]
 for x in charges:front.append(front[-1]+x)
 return max(front[b+q+1]-front[b-q] for b in range(lo+q,hi-q+1))
@lru_cache(20000)
def hits(n,L,h,c):
 rows,b=dart2.bands(n,L,h,c)
 return sorted(rows,key=lambda u:(len(u),-max(u))),b
def shortpay(n,L,h,c,o,z,f):
 if L>=h:return 0
 costs=tether9.rates(n,c,o,z,h)
 rows,cap=hits(n,L,h,c)
 start=cap-len(rows)
 toll=start
 for row in rows:
    if row[-1]<f:
        toll+=1
    elif all(costs[x]>0 for x in row):
        toll+=1
        for x in row:costs[x]-=1
 return toll
def caphit(n,h,c,a,z,e):
 D=min(h-1,max(0,a-1-c));r=a-isqrt(z)
 if r<=0 or r*r<=e:return 0
 if reach24.forced(h,D,r)>e:return n
 if not D:return 0
 v=min(r-1,e//r)
 while not reach24.allow(h,r,e,v,r,D):
    v-=1
    if v<0:return n
 return max(0,a-1-v)
def lilac(B,G,X,goal,dbg):
 n=B.N;k=B.K;h=B.H;o=G.hi;z=G.hz;L=B.lower()
 if h<=4 or h<=k or z>n*n//5 or o>=n//2:return False
 U=Improved(n,n,k,k,h,h,True)
 Y=Geometry(U,G,2)
 nr=[Y.near(i)for i in range(1,(h-2)//3+1)]
 adjusted=min((mixed.avoided(B,t)+sum(nr[:t-1]))//t for t in range(1,2+(h-2)//3))
 S1=star(n,1,h)
 if h>=6:
    off=min(tilt.pocket(U,G,t,nr,o,True)for t in range(2,min(3,h-2)+1))
    adjusted=min(off,adjusted)
 ask=adjusted+S1-goal
 if ask<=0:return True
 a=min(X.A,X.T)
 e=G.he
 mid=a>=h-1 and (a-h+2)**2>z and e<h*(h-1)//2
 for t in range(max(1,a-h+2 if mid else 1),(n+1)//2+1):
    loss=reach24.cost(n,L,h,t-1,a-1,max(0,a-isqrt(z)),e,ask)
    if loss>=ask:continue
    f=caphit(n,h,t-1,a,z,e)
    if f>=n:continue
    loss=max(loss,dart3.price(n,L,h,t-1,f))
    if loss>=ask:continue
    ctr=pebble19.central(n,t,a,z,o,e)
    if loss+ctr>=ask:continue
    joint=shortpay(n,L,h,t-1,o,z,f)
    if joint>=ask:continue
    if t<=o:return False
    d=t-o
    if mid:d=max(d,a-h+2)
    R=0
    for u in range(min(n-o-1,z//d)+1):
        w=min(o+u,h)
        rest=z-u*d
        rv=star(n,1,w)+rest
        free=star(n,1,o+u)+rest
        E=(n-1)//6 if L>=5 else pebble19.crooked(n,t,o+u,rest)
        pay=min(rv,(free+E)//2)
        R=max(R,pay+adjusted-goal-loss)
    if R>0:
       if dbg:print('lilac',n,h,t,'loss',loss,'joint',joint,'ctr',ctr,'need',ask,'short',R,flush=True)
       return False
 return True

last=gates
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 v=last(B,G,limit,level,refined,dbg,early)
 n,k,h=B.N,B.K,B.H
 goal=(B.budget4()+G.minimum(n))//4
 if not level or v[0]<=goal or G.hi!=G.lo:return v
 X=Geometry(B,G,level)
 a=min(X.A,X.T);L=B.lower()
 if k!=4:return v
 if G.hz-G.lz>20 or G.he-G.le>20:return v
 if h>k and lilac(B,G,X,goal,dbg):return goal,1,'lilac'
 price=cloud45.cross(n,L,G.hi,G.hz,G.he,a)
 loss=dart3.loss(n,L,h)
 if price<=goal+loss:return goal,0,'cloud45'
 if B.branch==1:
    # Families with a pair or ≥2 triples. Those missing both fixed points contain two prescribed points if there is no pair.
    rawcost=star(n,1,h)+star(n-1,1,3)+n-4
    if rawcost<=goal+loss and price<=goal+gain(B)-1+loss:return goal,0,'scarlet'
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








