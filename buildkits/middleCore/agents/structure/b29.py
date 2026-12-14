"""Both overlap possibilities on the second branch at k=h=9."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from corridor import *
import mosaic,narrowed,spindle,reservoir,blade,center
spindle.install()
def safe_near(X,s):return narrowed.inner_near(X,s) if s else 0
Geometry.near=safe_near

class Both(Thin):
    @lru_cache(2000)
    def cost(self,t):
        return max(cover_two(self.M,9,9,t,j,9,9)for j in (1,8))

def second(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    n=B.N
    assert 120<=n<=157 and B.N==B.M and B.K==B.U==B.H==B.V==9 and B.branch==2 and B.pair
    if early is None:early=(B.budget4()+G.minimum(n))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(n))//3))//4)
    if G.lo==G.hi<n and G.la==G.ha and (n-G.lo+1-G.la)%2:return early,0,'parity'
    X=Geometry(B,G,2)
    A=[X.near(i)for i in (1,2)];W=[0,A[0],sum(A)]
    rho=mosaic.bonus(X)
    cost=min((B.cost(t)-rho+w)//t for t,w in enumerate(W,1))
    if cost<=goal:return cost,10,'raw'
    region=tariff.projected(n,n,G)
    if not region:return -1,0,'empty'
    v=region[0]
    e63=27*W[1]+63*n+sixty.united_loss(n,10,10,9,G.hi,G.hz,min(X.A,X.T))
    def cap(q,ex,held):
        value=4*((v+ex-tariff.baseline(B,10,q,held))//q+2)+1
        return (value+B.budget4())//4+1
    alt=cap(63,e63,[])
    if alt<=goal:return alt,10,'triple'
    ext=blade.skyline(B,G)
    if ext<=goal:return ext,10,'spacing'
    cost=min(cost,ext)
    held=[]
    for _ in range(6):
        allow=tuple((goal+sum(held)+1)*t-w-1 for t,w in enumerate(W,1))
        vals=stepcosts(B,G,10,allow)
        if held:vals=[max(a,b)for a,b in zip(held,vals)]
        if held==vals:break
        held=vals
        if cost-sum(held)<=goal:return goal,10,'fee'
    v63=cap(63,e63,held)
    if v63<=goal:return goal,10,'prime'
    ind=reservoir.independent(B,G,X,A,2,8)
    cost=min(cost,ind)
    score=max(goal,min(v63,cost-sum(held)))
    if dbg:print('branch2',goal,A,'raw',cost-goal,'loss',sum(held),'triple',v63-goal)
    return score,10,'upper'

def sweep(a,b=None,budget=120000):
    if b is None:b=a
    verifier.estimate=second
    start=perf_counter();bad=total=0
    for n in range(a,b+1):
        B=Both(n,n,9,9,9,9,False,2,True)
        s,f=verifier.prove(B,maxboxes=budget)
        bad+=f is not None;total+=s['boxes']
        print('FAIL' if f else 'PASS',n,s['boxes'],round(perf_counter()-start,2),dict(s),f,flush=True)
        if f:second(B,f[0],dbg=True)
    print('Sweep',a,b,bad,total,round(perf_counter()-start,2),flush=True)
    return bad
if __name__=='__main__':
    if sweep(*[int(x)for x in sys.argv if x.isdigit()]):sys.exit(2)
