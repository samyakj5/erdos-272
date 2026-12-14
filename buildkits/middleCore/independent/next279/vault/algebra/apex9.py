"""Raise the triple charge across a rooted threshold."""
import prism
from prism import *
import sixty,tariff,reservoir,narrowed,flank,lantern,mosaic
from itertools import accumulate
from functools import cache
from time import perf_counter

def tariff9(B,G,X,W,g,y=0,q=63,dbg=False):
    n=B.N
    goal=(G.minimum(n)+B.budget4())//4
    region=tariff.projected(n,n,G)
    if not region:return -1
    extra=q*(gain(B)-g)+17*(star(n,2,B.V)-y)+27*W[1]+sixty.united_loss(n,10,10,10,G.hi,G.hz,min(X.A,X.T))
    J=narrowed.inner_near(Geometry(replace(B,branch=2),G,2),1)
    saving=(star(n,2,B.V)-y+17*(W[1]-min(J,W[1]))+1)//2
    extra-=saving
    if dbg:print('split',W[1],J,saving)
    held=[]
    for it in range(7):
        cap=4*((region[0]+extra-tariff.baseline(B,9,63,held))//q+2)+1
        val=(cap+B.budget4())//4+1
        if val<=goal:return val
        allow=[(goal+g+sum(held)+1)*t-w-1+y for t,w in enumerate(W,1)]
        vals=flank.stepcosts(B,G,9,allow)
        if held:vals=[max(x,z)for x,z in zip(held,vals)]
        if vals==held:break
        held=vals
    if dbg:print('tariff',g,y,W[1],val-goal,sum(held))
    return val
def cut(B,G,goal,level=2,dbg=False):
    assert B.K==B.U==9 and B.V==B.H==10 and B.N==B.M and 80<=B.N<=149 and B.branch==1
    n=B.N;k=9
    X=Geometry(B,G,level)
    W=[0]+list(accumulate(narrowed.inner_near(X,i)for i in (1,2)))
    p=gain(B)-k
    full=tariff9(B,G,X,W,0,n-2,dbg=dbg)
    if full<=goal:return full,63,'closed'
    rho=mosaic.bonus(X)
    short=min((min(lantern.adjcost(B,t)-(n-2)-rho,B.cost(t)-rho)+w)//t for t,w in enumerate(W,1))
    if short>goal:
        held=[]
        for i in range(7):
            allow=[(goal+sum(held)+1)*t-w-1+(n-2) for t,w in enumerate(W,1)]
            vals=flank.stepcosts(B,G,9,allow)
            if held:vals=[max(x,z)for x,z in zip(held,vals)]
            if vals==held:break
            held=vals
            if short-sum(held)<=goal:break
        short=max(goal,short-sum(held))
    if short>goal:return full,9,'tooShort'
    hard=tariff9(B,G,X,W,p,0,dbg=dbg)
    return max(short,hard),9,'core'
def bridge(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    n=B.N
    if early is None:early=(B.budget4()+G.minimum(n))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(n))//3))//4)
    if G.hi==G.lo and G.la==G.ha and G.hi<n and (n-G.hi+1-G.la)%2:return early,0,'parity'
    if not level:return (B.cost(1),1,'coarse')
    old=blade.skyline(B,G)
    if old<=goal:return old,9,'spacing'
    a=cut(B,G,goal,level,dbg)
    if a[0]<=goal:return a
    return min(a,prism.check(B,G,limit,level,refined,dbg,early))
def go(n):
    B=march.Slender(n,n,9,9,10,10,False,1,False)
    verifier.estimate=bridge
    st=perf_counter()
    s,f=verifier.prove(B,maxboxes=180000)
    if f is None:print('PASS',n,n,9,10,10,1,s['boxes'],round(perf_counter()-st,2),dict(s),flush=True)
    else:print('FAIL',B,s['boxes'],f,flush=True);cut(B,f[0],(B.budget4()+f[0].minimum(n))//4,dbg=True)
    print('Sweep',n,n,9,10,int(not f),1,int(bool(f)),s['boxes'],flush=True)
if __name__=='__main__':
    for j in [int(z)for z in sys.argv if z.isdigit()]:go(j)

