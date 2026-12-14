from stride18 import *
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
def dice(B,G,X,goal,dbg):
 n=B.N;k=B.K;h=B.H;o=G.hi;z=G.hz;L=B.lower()
 if z>n*n//5 or o>=n//2:return False
 U=Improved(n,n,k,k,h,h,True)
 Y=Geometry(U,G,2)
 nr=[Y.near(i)for i in range(1,(h-2)//3+1)]
 off=min(tilt.pocket(U,G,t,nr,o,True)for t in range(2,min(3,h-2)+1))
 A=max(0,S.m(n)-G.D//4+3)
 uc=tilt.rootplus(n,n,L-1,h,A,o,G.hz,n-G.lo,min(X.A,X.T))
 S1=star(n,1,h)
 ordinary=min(S1,(star(n,2,h)+uc)//2)
 adjusted=min(off,min((mixed.avoided(B,t)+sum(nr[:t-1]))//t for t in range(1,2+(h-2)//3)))
 full=raw(n,k)-((n+1)**2-G.minimum(n))//4
 ask=min(ordinary+adjusted-goal,off+S1-full)
 if dbg:print('dice',goal,off,adjusted,ordinary,full,ask)
 if ask<=0:return True
 a=min(X.A,X.T)
 mid=a>=h-1 and (a-h+2)**2>z and G.he<h*(h-1)//2
 if B.branch==1:
    zsave=z
    level=2;limit=8
    v=gappair.launch(B,G,limit,level,True,dbg,goal)
    W=[0]+([X.near(1)]if L>=5 else [])
    p=mosaic.bonus(X)
    amt=min(v[0] if v[2] in ("field","mix1","away","seat","center","discount","private","skipend","hull","bridge","breaklight","pivot","economy","light","price","clash","pack","raise","pair") else 10**10,min((B.cost(t)-p+w)//t for t,w in enumerate(W,1)))
    net=10**12
    if h>k:
       Y=Geometry(Improved(n,n,k,k,h,h,True),G,level)
       z=0
       for s in range(1,min((h-2)//3+1,limit)+1):
          if s>1:z+=Y.near(s-1)
          net=min(net,star(n,1,h)+(mixed.avoided(B,s)+z)//s)
          amt=min(amt,star(n,1,h)+(mixed.avoided(B,s)+z-p)//s)
       if L>=5 and amt>goal:
          A=max(0,S.m(n)-G.D//4+3)
          cc=ing.chargegrid(n,L-1,k,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,0,ing.INF,False,h)
          totalC=star(n,2,h)+cc
          z=0
          for s in range(2,min((h-2)//3+1,limit)+1):
             if s>2:z+=Y.near(s-1)
             amt=min(amt,(s*totalC+2*(mixed.avoided(B,s)+z-p))//(2*s))
          if dbg:print('newslots',X.A,X.T,s,cc,totalC,p,amt,goal)
       z=zsave
    ask=min(ask,amt-goal)
    if ask<=0:return True
 @cache
 def charges(b):
    if k!=L:return b
    held=[]
    for _ in range(8):
        need=b+sum(held)
        if need>=ask:return need
        allow=[i*(goal+need+1)-w-1 for i,w in enumerate(W,1)]
        vals=flank.stepcosts(B,G,h,allow)
        if held:vals=[max(x,y)for x,y in zip(held,vals)]
        if vals==held:break
        held=vals
    return b+sum(held)
 for t in range(max(1,a-h+2 if mid else 1),(n+1)//2+1):
    loss=reach24.cost(n,L,h,t-1,a-1,max(0,a-isqrt(z)),G.he,ask)
    if loss>=ask:continue
    loss=charges(loss)
    if loss>=ask:continue
    q=isqrt(G.he)
    if t<=a-q-1 and (a-q)**2>z:
        alt=shortfield(n,t-1,o,z,a-1-q,n-a+q,G.he)
        if alt+off<=full+loss or alt+adjusted<=goal+loss:continue
    if t<=o:
        if dbg:print('outer',t,loss,ask,'short',alt if t<=a-q-1 and (a-q)**2>z else 0)
        return False
    d=t-o
    j=(isqrt(1+8*z)-1)//2
    if mid:d=max(d,a-h+2)
    R=0
    for u in range(min(n-o-1,z//d)+1):
        w=min(o+u,h)
        rv=star(n,1,w)
        rv2=min(rv,(star(n,2,w)+uc)//2) 
        rest=z-u*d
        if j<a and j<d:
            q=min(h,o+j)
            rv=min(rv,star(n,1,q)-rest)
            rv2=min(rv2,rv,(star(n,2,q)+uc)//2-rest)
        free=star(n,1,o+u)+rest
        E=((n-1)//6 if L<=6 else 0) if L>=5 else (n-1)//2+(n-1)//4
        pay=min(rv2+rest,(free+E)//2)
        R=max(R,min(rv+off-full+rest,pay+adjusted-goal)-loss)
    if dbg:print('gcd',t,loss,ask,uc,d,R)
    if R>0:return False
 return True
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 goal=(B.budget4()+G.minimum(B.N))//4
 val=baseGate(B,G,limit,level,refined,dbg,early)
 if not level or val[0]<=goal or B.H<=B.K or B.H<6:return val
 X=Geometry(B,G,level)
 if dice(B,G,X,goal,dbg):return goal,0,'dice'
 return val
step16.gates=gates
if __name__=='__main__':step16.run(*(int(v)for v in sys.argv if v.isdigit()))

