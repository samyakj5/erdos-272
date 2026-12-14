"""Private-triple price after removing paid short regular members."""
from lensgrid import *
import cavity as cv
import arc as ar

@cache
def shortcost(b,L):
    return sum(min(i,b-i+1) for i in range(3,min(L,b+1)))
@cache
def longcost(b,L):
    return S.m(b)-shortcost(b,L)
@lru_cache(80000)
def primegrid(b,L,q,r):
    def charge(w):
        result=q*(S.m(b)-S.m(w))-comb(b,3)+comb(w,3)-comb(max(0,w-q),3)
        result+=sum((q-i+2)*min(i,w-i+1)for i in range(3,min(L,w+1)))
        x=longcost(w,L)-longcost(b,L)+r
        for i in range(w,L-1,-1):
            if x<=0:break
            v=min(i,w-i+1,x)
            result+=max(0,q-i+2)*v
            x-=v
        return result
    return min(charge(w)for w in range(b+1))

@cache
def baseprice(n,L,q):
    return q*(S.goal(n)-S.M(n))+sum(primegrid(S.bnd(n,d),L,q,0)if d in S.P else q*shortcost(S.bnd(n,d),L)
                        for d in range(2,(n-1)//2+1))

def baseline(B,L,q,val):
    def one(n):
        result=baseprice(n,L,q)+q*sum(val)
        for d in S.P:
            if d>=len(val) or not val[d]:continue
            b=S.bnd(n,d)
            result+=primegrid(b,L,q,val[d])-primegrid(b,L,q,0)-q*val[d]
        return result
    return min(one(n)for n in range(B.N,B.M+1))

def losses(B,L,allow):
    M=B.M;N=B.N;k=B.K
    table=[ar.gaps(M,k,B.V,t,x)for t,x in enumerate(allow,1)]
    base=[max(0,max(v)-comb(max(0,L-j)+1,2))for j,v in enumerate(zip(*table),1)]
    values=[0,0]
    for d in range(2,(N-1)//(L-1)+1):
        g=1+(N-1)//d
        def debt(j):return ar.erosion(g,L,j)
        best=debt(k+1)
        for j,v in enumerate(base,1):
            e=debt(j)
            if e+v>=best:continue
            if d>=10:
                best=e+v;continue
            hi=min(best-e,80)
            lo=v
            while lo<hi:
                m=(lo+hi)//2
                test=any(cv.capacity(N,M,L,j,d,m,t)+ar.common(M,k,B.V,t,j)<=w for t,w in enumerate(allow,1))
                if test:lo=m+1
                else:hi=m
            best=e+lo
        values.append(best)
    return values

def reserve(B):
    if B.branch==1:return B.K
    M=B.M;k=B.K
    if getattr(B,'pair',True):return M
    if B.H>k:return min(M,B.V)
    if B.V==k:return min(M,k*(k-1)+1)
    return min(M,max(B.V,k*(k-1)+1))

def newer(B,G,goal,level=2,limit=8,dbg=False):
    K=B.lower();V=B.V
    if K not in QT or B.through or not level:return (INF,0,'tariff')
    assert B.K==B.U and B.branch in (1,2)
    region=projected(B.N,B.M,G)
    if not region:return (-1,0,'tariff')
    price=QT[K]
    js=[K]+([K+1] if K==10 and B.H>=11 else [])
    N=B.N;M=B.M
    X=Geometry(B,G,level)
    stop=min((K-2)//3+1,limit)
    W=[0]+list(accumulate(X.near(i)for i in range(1,stop)))
    given=gain(B)-B.K if B.branch==1 else 0
    short=0
    if B.branch==1:
        short=min((min(adjcost(B,t),B.cost(t)-bounty(X))+w)//t for t,w in enumerate(W,1))
        if short>goal:
            ar.gridloss=cv.cavity
            try:short=ar.subtract(B,X,K,W,short,0,goal,dbg)
            finally:ar.gridloss=cv.gridloss
    extra={}
    for j in js:
        q=QT[j]
        fe=price-comb(K-1,2)
        val=fe*W[1]+q*reserve(B)
        if j>K:
            val+=(q-comb(j-1,2)-fe)*unipr(B,G,j)+(q-price)*star(M,1,V)
        extra[q]=val+united_loss(M,K,j,V,G.hi,G.hz,min(X.A,X.T))
    best=INF
    held=[]
    lower=(B.budget4()+G.minimum(N))//4
    for step in range(3):
        if step:
            allow=[(lower+given+sum(held)+1)*t-w-1 for t,w in enumerate(W,1)]
            vals=losses(B,K,allow)
            if held:vals=[max(x,y)for x,y in zip(held,vals)]
            if held==vals:break
            held=vals
        for q,ex in extra.items():
            cap=4*((region[0]+ex-baseline(B,K,q,held))//q+2)+1
            best=min(best,(cap+B.budget4())//4+1)
            if dbg:print('tariff',B.N,K,q,'step',step,'paid',sum(held),'margin',best-lower,'short',short-lower)
        if best<=goal:break
    return (max(short,best),K,'tariff')
