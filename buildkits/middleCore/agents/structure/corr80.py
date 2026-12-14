"""All h=k=10.  Run with start and end board sizes and optional --boost --side."""
from pathlib import Path
import sys
where=Path(__file__).resolve().parent
sys.path[:0]=[str(where.parent/'algebra/check80'),str(where.parent/'algebra'),str(where.parent.parent/'independent/next279/algebra')]
from blade import *
from witnesses import cover_two
import tariff,sixty
if not __debug__:raise RuntimeError('Keep assertions enabled.')
if '--boost' in sys.argv:
    import reactor
    def params(X,s):
        B=X.B;G=X.G
        assert 1<=s<=5 and B.lower()>=3*s+2 and 80<=B.N<=B.M<=240
        return (B.N,B.M,B.lower(),s,G.D,X.A,X.T,min(X.mid,100000000),
                G.hi,G.hz,G.he,X.level,G.lo,G.la,G.ha)
    def fast_near(X,s):
        if X.B.N>=150:return reactor.near(X,s)
        v=reactor.near_min(*params(X,s))
        if s!=1 or not X.level:return v
        B=X.B;G=X.G
        A=max(0,S.m(B.N)-G.D//4+3)
        return min(v,reactor.oldseats(B.M,B.N,B.lower()-1,B.V,A,G.hi,G.hz,B.M-G.lo,X.mid,min(X.A,X.T)))
    Geometry.near=fast_near

class Full(Thin):
    # Branch-one budget and near counts, without assuming any witness pattern.
    def cost(self,t):return INF

@cache
def many(n,k,t,tag,strict=False):
    first=lambda r:r*star(n,t,k)-k*comb(r,2)
    vals=[first(k-3)]
    vals += [cover_two(n,k,k,t,j,k-1,k-1) for j in range(2,k-3)]
    if strict:return max(vals)-(n-2)
    dense=max(0,tag-(n-2)-5)
    vals += [cover_two(n,k,k,t,j,k-2,k)-t*dense for j in range(1,k-2)]
    vals.append(cover_two(n,k,k,t,k-3,k-1,k-1)-t*dense)
    j=k-2
    for b in range(1,j):
        v=first(b)+(j-b)*star(n,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        vals.append(v+star(n,t,1)-j-t*dense)
    return max(vals)-(n-2)

@cache
def window(n,L):
    return sum(n-(L-1)*d for d in range(1,(n-1)//(L-1)+1))

@cache
def two(n,t,u,v,j,k=10):
    def missing(u):
        b=k-u
        return b*star(n,t,b)-b*b*(2*u+b-1)//2
    if j==0:base=min(u*star(n,t,v)-v*comb(u,2),v*star(n,t,u)-u*comb(v,2))
    else:base=cover_two(n,k,k,t,j,u,v)
    return base+missing(u)+missing(v)

@cache
def weak(n,t,low=6,i=3,high=8):
    return max(two(n,t,u,v,j) for u in range(low,high+1)
               for v in range(u,high+1) for j in range(i+1))

def test(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    n=B.N;k=B.K
    assert n==B.M and 80<=n<=119 and k==10==B.U==B.H==B.V and B.branch==1 and not B.through
    if early is None:early=(B.budget4()+G.minimum(n))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(n))//3))//4)
    X=Geometry(B,G,level)
    W=[0]+list(accumulate(X.near(i)for i in (1,2)))
    price=gain(B);g=price-k
    short=min((many(n,k,t,price,True)+w)//t for t,w in enumerate(W,1))
    cheap=min((weak(n,t)+w)//t-g for t,w in enumerate(W,1))
    region=tariff.projected(n,n,G)
    if not region:return (-1,0,'empty')
    V=region[0]
    def improve(held,x,y=0):
        allow=tuple((goal+x+sum(held)+1)*t-w-1+y for t,w in enumerate(W,1))
        vals=stepcosts(B,G,k,allow)
        if held:vals=[max(a,b)for a,b in zip(held,vals)]
        return vals
    held=[]
    if short>goal:
        for _ in range(5):
            vals=improve(held,0,n-2)
            if vals==held:break
            held=vals
            if short-sum(held)<=goal:break
        short=max(goal,short-sum(held))
    extra=44*W[1]+12*window(n,6)+17*(n-2)+k*80
    extra+=sixty.united_loss(n,k,k+1,k,G.hi,G.hz,min(X.A,X.T))
    def tariff_bound(q,ex,held):
        cap=4*((V+ex-tariff.baseline(B,k,q,held))//q+2)+1
        return (cap+B.budget4())//4+1
    std=27*W[1]+k*63+sixty.united_loss(n,k,k,k,G.hi,G.hz,min(X.A,X.T))
    if short>goal:
        warm=tariff_bound(63,std+63*g,held)
        more=tariff_bound(80,extra+80*g,held)
        loose=min((weak(n,t)+w-(n-2))//t for t,w in enumerate(W,1))-sum(held)
        if dbg:print('many',short-goal,warm-goal,more-goal,loose-goal,'loss',sum(held))
        short=max(goal,min(short,warm,max(more,loose)))
    dense=max(0,price-(n-2)-5)
    dshort=min((many(n,k,t,price)+w)//t for t,w in enumerate(W,1))
    if dshort>goal:
        held=[]
        cheapd=min((weak(n,t)+w-(n-2))//t for t,w in enumerate(W,1))-dense
        for _ in range(5):
            vals=improve(held,dense,n-2)
            if vals==held:break
            held=vals
            if dshort-sum(held)<=goal:break
        dshort=max(goal,dshort-sum(held))
        if dshort>goal:
            warm=tariff_bound(63,std+63*(g-dense),held)
            more=tariff_bound(80,extra+80*(g-dense),held)
            dshort=max(goal,min(dshort,warm,max(more,cheapd-sum(held))))
            if dbg:print('dense',dshort-goal,warm-goal,more-goal,cheapd-sum(held)-goal,'loss',sum(held))
    short=max(short,dshort)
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
    return max(short,best),k,('many' if short>best else 'corridor')

def sweep(a,b=None,budget=200000):
    if b is None:b=a
    assert 80<=a<=b<=119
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
