"""Repeated AP subwindows against a single overlap of two short witnesses."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from corridor import *
import corridor,mosaic,spindle,narrowed
spindle.install()
Geometry.near=narrowed.inner_near
@cache
def maxreg(n):
    return max(sum(max(0,min(t-g//d,2+(n-1)//d-t))
                   for t in (8,9) for d in range(2,(n-1)//(t-1)+1)
                   if g%d==0)for g in range(1,n))
@cache
def special(n,t):
    def mis(u,b):
        return b*star(n,t,b)-b*b*(2*u+b-1)//2
    return max(two(n,t,p,v,j)-mis(p,10-p)+mis(p,9-p)
               for p in range(4,9)for v in range(6,9)
               for j in range(2 if p==4 else 3 if p==5 else 4))
@cache
def small(n,t):
    return max(cover_two(n,10,10,t,j,7,10)for j in range(1,7))
def test(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    n=B.N;k=B.K
    assert n==B.M and 120<=n<=175 and k==10==B.U==B.H==B.V and B.branch==1 and not B.through
    if early is None:early=(B.budget4()+G.minimum(n))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(n))//3))//4)
    old=corridor.test(B,G,limit,level,refined,dbg,early)
    if old[0]<=goal:return old
    X=Geometry(B,G,level)
    W=[0]+list(accumulate(X.near(i)for i in (1,2)))
    price=gain(B);g=price-k
    region=tariff.projected(n,n,G)
    if not region:return (-1,0,'empty')
    V=region[0]
    def improve(held,x,y=0):
        allow=tuple((goal+x+sum(held)+1)*t-w-1+y for t,w in enumerate(W,1))
        vals=stepcosts(B,G,k,allow)
        if held:vals=[max(a,b)for a,b in zip(held,vals)]
        return vals
    extra=44*W[1]+12*window(n,6)+17*(n-2)+k*80
    extra+=sixty.united_loss(n,k,k+1,k,G.hi,G.hz,min(X.A,X.T))
    def tariff_bound(q,ex,held):
        cap=4*((V+ex-tariff.baseline(B,k,q,held))//q+2)+1
        return (cap+B.budget4())//4+1
    std=27*W[1]+k*63+sixty.united_loss(n,k,k,k,G.hi,G.hz,min(X.A,X.T))
    tiny=min((small(n,t)+w-(n-2))//t for t,w in enumerate(W,1))
    if tiny>goal:
        held=[]
        for _ in range(6):
            vals=improve(held,0,n-2)
            if vals==held:break
            held=vals
            if tiny-sum(held)<=goal:break
        tiny=max(goal,tiny-sum(held))
    x=max(0,price-(n-2)-maxreg(n))
    cheapx=min((special(n,t)-mosaic.bonus(X)+w-(n-2))//t for t,w in enumerate(W,1))-x
    stdx=std+63*(g-x)
    exx=extra+80*(g-x)+17*5*(n-2)
    held=[];hit=INF
    for i in range(7):
        if i:
            vals=improve(held,x,n-2)
            if vals==held:break
            held=vals
        v=max(cheapx-sum(held),tariff_bound(80,exx,held))
        if v>goal:v=min(v,tariff_bound(63,stdx,held))
        hit=min(hit,max(goal,v) if i else v)
        if dbg:print('hits',n,goal,W,'tiny',tiny-goal,'cheap',cheapx-sum(held)-goal,'special',v-goal,'loss',sum(held))
        if hit<=max(tiny,goal):break
    short=max(tiny,hit)
    r=3+(n-2)//5
    std+=63*(r-k)
    extra+=80*(r-k)
    g=price-r
    cheap=min((weak(n,t)+w)//t-g for t,w in enumerate(W,1))
    held=[];best=INF
    for i in range(6):
        if i:
            vals=improve(held,g)
            if vals==held:break
            held=vals
        cold=tariff_bound(80,extra,held)
        few=max(cheap-sum(held),cold)
        if few>goal:
            for low,high in ((5,9),(6,9)):
                h=min((weak(n,t,low,3,high)+w)//t-g for t,w in enumerate(W,1))
                if h-sum(held)>=few:continue
                ex=extra-9*W[1]-12*window(n,6)+(6 if low==5 else 12)*window(n,low)
                few=min(few,max(h-sum(held),tariff_bound(80,ex,held)))
                if few<=goal:break
        if few>goal:
            few=min(few,tariff_bound(63,std,held))
        best=min(best,max(goal,few) if i else few)
        if dbg:print('check',n,goal,W,'many',short-goal,'cheap',cheap-goal-sum(held),
                     'cold',cold-goal,'few',few-goal,'loss',sum(held))
        if best<=max(short,goal):break
    return min(old,(max(short,best),k,('cluster' if short>best else 'few')))

def sweep(a,b=None,budget=200000):
    if b is None:b=a
    assert 120<=a<=b<=175
    verifier.estimate=test
    start=perf_counter();bad=total=0
    for n in range(a,b+1):
        B=Full(n,n,10,10,10,10,False,1,False)
        s,f=verifier.prove(B,maxboxes=budget)
        bad+=f is not None
        total+=s['boxes']
        print('FAIL' if f else 'PASS',n,s['boxes'],round(perf_counter()-start,2),dict(s),f,flush=True)
        if f:test(B,f[0],dbg=True)
    print('Sweep',a,b,bad,total,round(perf_counter()-start,2),flush=True)
    return bad

if __name__=='__main__':
    if sweep(*[int(x)for x in sys.argv if x.isdigit()]):sys.exit(2)
