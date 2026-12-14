from prism import *
from economy import *
import inside14 as ing
ing.install()
rawSlots=Geometry.near
def slotGate(X,t):
 r=rawSlots(X,t)
 if t!=1 or X.B.M!=X.B.N or X.B.lower()<5 or not X.level:return r
 n=X.B.N;G=X.G
 return min(r,ing.entrance(n,X.B.lower()-1,X.B.V,max(0,S.m(n)-G.D//4+3),G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T))
Geometry.near=slotGate
import gappair,flank,dart2,mosaic
import dart2, mixed,tether,tether9
import math
from time import perf_counter
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 n=B.N;k=B.K;h=B.H;L=B.lower()
 assert n==B.M and k==B.U and h==B.V and 4<=k<=6 and h<=12
 if early is None:early=(B.budget4()+G.minimum(n))//4
 if G.hi==G.lo and G.la==G.ha and G.hi<n and (n-G.hi+1-G.la)%2:return early,0,'parity'
 goal=max(early,(B.budget4()+G.D-max(2,(G.D-G.minimum(n))//8))//4)
 v=gappair.launch(B,G,limit,level,refined,dbg,goal)
 if v[0]<=goal or not level:return v
 X=Geometry(B,G,level)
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
       uc=ing.chargegrid(n,L-1,k,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,0,ing.INF,False,h)
       raw=star(n,2,h)+uc
       z=0
       for s in range(2,min((h-2)//3+1,limit)+1):
          if s>2:z+=Y.near(s-1)
          amt=min(amt,(s*raw+2*(mixed.avoided(B,s)+z-p))//(2*s))
       if dbg:print('newslots',X.A,X.T,s,uc,raw,p,amt,goal)
 if amt<=goal:return (amt,0,'radius')
 best=amt
 for ell in sorted(set([L,max(h,L)])):
    extra=dart2.loss(n,L,h)if ell>L else 0
    ceiling=amt-extra
    if ell>L:
        ceiling=min(ceiling,net-tether.dual(n,L,h,G.hi,G.hz))
        if ceiling>goal and G.hi<n//2:
            ceiling=min(ceiling,net-tether9.check(n,L,h,G.hi,((G.hz+43)//44)*44))
        if ceiling<=goal:return goal,ell,'tether'
    held=[]
    for i in range(9):
        need=sum(held)+extra
        allow=[t*(goal+need+1)-w-1 for t,w in enumerate(W,1)]
        vals=flank.stepcosts(B,G,ell,allow)
        if held:vals=[max(x,z)for x,z in zip(held,vals)]
        if vals==held:break
        held=vals
        best=min(best,ceiling-sum(held))
        if best<=goal:return (goal,ell,'loss')
    if ell>L and G.hi<n//2 and best>goal:
        best=min(best,net-tether9.check(n,L,h,G.hi,G.hz)-sum(held))
        if best<=goal:return goal,ell,'clasp'
    if dbg:print('grid',L,ell,goal,p,v,amt,extra,sum(held),W,best)
 return (best,0,'arcade')
def run(n,k,h,j):
 B=march.Slender(n,n,k,k,h,h,False,min(2,j),j==3)
 verifier.estimate=gates
 st=perf_counter()
 s,f=verifier.prove(B,maxboxes=90000)
 if f is None:print('PASS',n,n,k,h,h,j,s['boxes'],round(perf_counter()-st,2),dict(s),flush=True)
 else:print('FAIL',B,s['boxes'],f,flush=True)
 print('Sweep',n,n,k,h,int(not f),1,int(bool(f)),s['boxes'],flush=True)
if __name__=='__main__':run(*(int(v)for v in sys.argv if v.isdigit()))





