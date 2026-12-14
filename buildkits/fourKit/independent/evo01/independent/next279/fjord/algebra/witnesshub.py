"""Interior short witnesses and their regular loss when absent."""
from gappair import *
from ranker import ranked
from press import widthc
import fleet as fl
@cache
def inflation(M):
    a=[0]*M
    for g in range(2,M):
        a[g]=max(0,widthc(g)-sum(a[d]for d in div[g]if d<g))
    return tuple(a)
@lru_cache(50000)
def interest(M,cap,radius):
    a=inflation(M)
    def each(g):return sum(a[d]*((cap+2*d-2)//d) for d in div[g])
    vals=[each(g)for g in range(1,min(M,radius+1))]
    return [0]+list(accumulate(sorted(vals*2+[0]*32,reverse=True)[:32]))
@lru_cache(100000)
def tariffs2(M,side,o,z,R,dist):
    # x is at most dist from p. Other point at least R+1 from ends.
    a=side-dist;b=R+1
    if a*b<=z or a<b:return 10**5,()
    cap=o+a+b-ceilroot(4*(a*b-z))
    if a-b>=z//b:cap=min(cap,o+z//b)
    rad=dist+M-side-R
    return cap,interest(M,cap,rad)

@cache
def long(v,k):return sum(min(h,v-h+1)for h in range(k,v+1))
@cache
def regular(v,k):
    # Least possible baseline loss for a common grid position of depth x, with v positions.
    return tuple((x,long(v,k)-sum(min(h,v-h+1,x)for h in range(k,v+1)))for x in range((v+1)//2,0,-1))
@lru_cache(330000)
def exacttax(v,k,q,j,u):
    if v<k or q>=(v+1)//2:return 0
    value=long(v,k)
    for x,tax in regular(v,k):
        if tax>=value:break
        if x>q:
            for i in range(k,min(j,v-q)+1):
                tax+=max(0,min(i,v-q-i+1,x-q)-max(0,i-u))
        value=min(tax,value)
    return value

@lru_cache(260000)
def smalltax(v,k,q,j,u):
    return min(exacttax(v,k,q,j,u),long(v,k)-long(v-1,k)+exacttax(v-1,k,q,j,u))

@lru_cache(160000)
def sanction(N,M,k,width,j,a,m):
    recover=[0]*(m+1)
    loss=0
    for d in range(2,(N-1)//(k-1)+1):
        v=(N-1)//d+1;w=(M-1)//d+1
        q=(width+d-2)//d+1
        if 2*q>=w+1:continue
        def paid(u):return min(smalltax(h,k,q,j,u)for h in range(v,w+1))
        cap=paid(j)
        if not cap:continue
        loss+=cap
        for u in range(a-1,min(j,m//d+1)):
            recover[d*u]+=cap-paid(u)
    return loss-max(recover)

def combo(B,G,twin,q,taxL):
    X=Geometry(B,G,2);M=B.M;N=B.N;k=B.K;L=B.lower()
    a=min(X.A,X.T);o=G.hi;z=G.hz;e=G.he;E=inner_data(a,o,z,e,X.mid)
    if not E:return False
    stop=(L-2)//3+1
    rebates=[0]+list(accumulate(X.near(i)for i in range(1,stop)))
    U=[star(M,t,k)for t in range(1,stop+1)]
    V=[star(M,t,B.V)for t in range(1,stop+1)]
    costs=[gapbound(M,L,t,a,o,z,e)for t in range(1,stop+1)]
    for m,v,cap in E:
        freq=m+1
        loss=max(0,M-B.V-1-cap)
        sub=loss*freq+(k-1)*comb(min(m,2*M//25)+1,2)
        raw=[u*m+w+d+min(v,c[m])-sub for u,w,d,c in zip(U,V,rebates,costs)]
        excess=[y-(t*q+t-1)for t,y in enumerate(raw,1)]
        if min(excess)<=0:continue
        if m==0:return False
        if not fiat(N,M,taxL,a,m,z,o,k,tuple(U),tuple(excess),loss,twin-q):return False
    return True

@lru_cache(90000)
def fiat(N,M,L,a,m,z,o,k,U,excess,loss,need):
    # If at most i of m+1 strip positions are common, at least m+1-i pay the cheaper amount.
    # Otherwise require a common (i+1)-subset of the consecutive strip for all central short progressions.
    root=z//(a-m)
    rs=isqrt(z)
    def ceilings(i):
        c=m+1-i
        return max(u-loss-(k-1)*m-(h+c-1)//c for u,h in zip(U,excess))
    opts=[(i,ceilings(i))for i in sorted({1,1+m//2,*range(2,1+m//2)},reverse=True)]
    for R in dict.fromkeys([root,(root+rs)//2,rs,rs+5,rs+11,(3*root+rs)//4,(root+3*rs)//4,root+1,root+3,rs+17]):
        if R>=min((M-o)//2,a-m):continue
        maxv,pen=tariffs2(M,a,o,z,R,m)
        if not pen:continue
        base=None
        for i,avail in opts:
            if avail<maxv*L+pen[L]:continue
            hi=min(30,avail//max(1,maxv))
            while hi>=L and hi*maxv+pen[hi]>avail:hi-=1
            if hi>=L and sanction(N,M,L,o+2*R,hi,i+1,m)>=need:return True
    return False

def checked(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if early is not None:
        early=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//9))//4)
    rank=ranked(B,G,level,limit,dbg)
    if early is not None and rank[0]<=early:return rank
    old=launch(B,G,limit,level,refined,dbg,early)
    if not level or (early is not None and old[0]<=early):return min(old,rank)
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    old0=min((B.cost(t)+sum(Geometry(B,G,2).near(i)for i in range(1,t)))//t for t in range(1,(B.lower()-2)//3+2))
    if old[2] in ('power','center','discount','economy','pair','pack','field','pivot','skipend','raise','light','seat','private'):old0=min(old0,old[0])
    if combo(B,G,old0,early,B.lower()):return early,0,'witness'
    return min(old,rank)
verifier.estimate=checked
if __name__=='__main__':run()
