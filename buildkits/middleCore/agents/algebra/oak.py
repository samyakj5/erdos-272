"""Raise the private price at every size dominated by the principal point c."""
from cedar import *
import cedar,tariff
from sixty import united_loss
from ranker import regularunits

# price q_j, cost counting the lower levels min(2,f), price remaining at one label.
rates={(6,9):(48,22,20),(7,9):(48,17,20),(8,9):(48,14,20),(9,9):(48,0,20),
       (6,10):(63,30,27),(7,10):(63,25,27),(8,10):(63,22,27),(9,10):(63,17,27),(10,10):(63,0,27)}
def bill(B,X,j):
    n=B.N;G=X.G;L=B.lower()
    q,a,b=rates[L,j]
    fee=smaller(n,B.V,G.hi,G.hz,min(X.A,X.T)) if j==9 else united_loss(n,10,10,B.V,G.hi,G.hz,min(X.A,X.T))
    return fee+a*star(n,2,B.V)+b*X.near(1)

def rate(B,G,goal,level=2,limit=8,dbg=False,prices=(10,9)):
    n=B.N;k=B.K;L=B.lower();given=gain(B)-k
    assert not B.through and n==B.M and k==B.U and k>=6
    region=tariff.projected(n,n,G)
    if not region:return (-1,0,'root')
    X=Geometry(B,G,level)
    entries=[]
    for j in prices:
        if j<L or (j>L and j>B.H):continue
        q,a,b=rates[L,j]
        neutral=region[0]+bill(B,X,j)
        if B.branch==2:
            gross=neutral+q*tariff.reserve(B)
            cut=gross
        else:
            gross=neutral+q*gain(B)-a*(n-2)
            cut=neutral+q*k
        entries.append((q,gross,cut))
    if not entries:return INF,0,'root'
    def upper(gross,q,held):
        price=tariff.baseline(B,L,q,held)
        return (4*((gross-price)//q+2)+1+B.budget4())//4+1
    first=min(upper(g,q,[])for q,g,_ in entries)
    if first<=goal or k<7:return first,0,'root'
    stop=min((L-2)//3+1,limit)
    W=[0]+list(accumulate(X.near(i)for i in range(1,stop)))
    raw=blade.skyline(B,G)
    rho=lantern.bounty(X)
    base=min((B.cost(t)-rho+w)//t for t,w in enumerate(W,1))
    if min(base,raw)<=goal:return min(base,raw),0,'root'
    def descend(short,c):
        adj=0 if short or B.branch==2 else given
        held=[]
        for i in range(5):
            u=min(c-sum(held),*(upper(full if short else cut,q,held) for q,full,cut in entries))
            if dbg:print('root',short,i,goal,c-goal,u-goal,sum(held),[(q,upper(full if short else cut,q,held)-goal)for q,full,cut in entries])
            if u<=goal:return goal
            if i==4:break
            allow=[(goal+adj+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=stepcosts(B,G,L,allow)
            if held:vals=[max(a,b)for a,b in zip(vals,held)]
            if vals==held:break
            held=vals
        return max(goal,u)
    if B.branch==2:return descend(False,min(base,raw)),1,'root'
    short=min(base,raw,min((little(B,t)-(n-2)-rho+w)//t for t,w in enumerate(W,1)))
    poor=descend(True,short)
    few=descend(False,min(raw-given,base))
    return max(poor,few),2,'root'

def oak(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if not level or B.K<6 or B.H<9 or B.through:
        return cedar.run(B,G,limit,level,refined,dbg,early)
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    if G.lo==G.hi and G.hi<B.N and G.la==G.ha and (B.N-G.hi+1-G.la)%2:
        return early,0,'parity'
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    previous=Geometry.near
    Geometry.near=nr.inner_near
    try:v=rate(B,G,goal,level,limit,dbg)
    finally:Geometry.near=previous
    if v[0]<=goal:return v
    return min(v,cedar.run(B,G,limit,level,refined,dbg,early))
verifier.estimate=oak
