from prism import *
import gappair,flank,dart2,mosaic
import dart4 as dart2
import math
from time import perf_counter
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 n=B.N;k=B.K;h=B.H;L=B.lower()
 assert n==B.M and k==B.U and h==B.V and 4<=k<=6 and h<=14
 if early is None:early=(B.budget4()+G.minimum(n))//4
 if G.hi==G.lo and G.la==G.ha and G.hi<n and (n-G.hi+1-G.la)%2:return early,0,'parity'
 goal=max(early,(B.budget4()+G.D-max(2,(G.D-G.minimum(n))//8))//4)
 v=gappair.launch(B,G,limit,level,refined,dbg,goal)
 if v[0]<=goal or not level:return v
 X=Geometry(B,G,level)
 W=[0]+([X.near(1)]if L>=5 else [])
 p=mosaic.bonus(X)
 amt=min(v[0] if v[2] in ("field","mix1","away","seat") else 10**10,min((B.cost(t)-p+w)//t for t,w in enumerate(W,1)))
 if amt<=goal:return (amt,0,'radius')
 best=amt
 for ell in sorted(set([L,max(h,L)])):
    extra=dart2.loss(n,L,h)if ell>L else 0
    held=[]
    for i in range(9):
        need=sum(held)+extra
        allow=[t*(goal+need+1)-w-1 for t,w in enumerate(W,1)]
        vals=flank.stepcosts(B,G,ell,allow)
        if held:vals=[max(x,z)for x,z in zip(held,vals)]
        if vals==held:break
        held=vals
        best=min(best,amt-sum(held)-extra)
        if best<=goal:return (goal,ell,'loss')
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

