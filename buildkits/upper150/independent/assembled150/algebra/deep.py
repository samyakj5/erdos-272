"""Additional small-threshold prices. Run active.py first."""
from slices import *
import rates2 as R2
from itertools import zip_longest
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'structure'))
from crosscuts import separator
oldchoice=Geometry.near
def opp(N,M,G,k,d):
    L=k-1
    A=max(0,S.m(N)-G.D//4+3)
    D=S.m(M)-A
    U=separator(M,A,d)
    b=S.bnd(M,d)
    v=(b-2)//(L-2)
    a=min(2,v)
    j=(b-1)//(L-1)
    excess=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
    def e(W):
        return min(U,active(W,G.hi,G.hz,M),S.eligible(M,D,W))
    E=e(L-1 if d==1 else d*(L-4)+2)
    E2=e(d*(2*L-6)+2) if a==2 else 0
    stars=excess
    if d>=2:
        stars+=max(2*a,a*(d-1))
        stars=max(stars,3*a)+d*(v-a)
    return E+E2+stars
@lru_cache(140000)
def alts(N,M,G,k):
    return sum(opp(N,M,G,k,d)for d in range(1,(M-1)//(k-2)+1))
def extra_near(X,s):
    val=oldchoice(X,s)
    if s==1 and X.B.lower()>=6 and X.level:
        val=min(val,alts(X.B.N,X.B.M,X.G,X.B.lower()))
    return val
Geometry.near=extra_near
PNEW=R2.QNEW
@lru_cache(80000)
def integrated(M,D,k,j):
    if k==j:return R2.totalprice(M,k,D)
    lo=R2.tables(k);hi=R2.tables(j)
    def bill(L,tab):
        sole,hub,mix=tab;l=L-2
        c=0
        for d in range(1,(M-1)//(l-1)+1):
            v=(S.bnd(M,d)-3)//(l-3)
            a=S.local(M,D,d,l,hub,False)
            if d>=2:
                leaf=S.local(M,D,d,l,mix,False)
                a+=max(leaf,(d-1)*v*mix[1])
                if d>=3:a=max(a,3*leaf)
            c+=a+2*S.U*S.local(M,D,d,l+1,sole,True)
        return c
    def subtract(x,y):
        v=0;R=[]
        for u,w in reversed(list(zip_longest(x,y,fillvalue=0))):
            v=max(v,w-u);R.append(v)
        R=R[::-1]
        return R[:len(y)]
    inc=[subtract(x,y) for x,y in zip(lo,hi)]
    inc[1]=[max(x,y) for x,y in zip(inc[1],inc[2])]
    return (bill(k,lo)+bill(j,inc)+2*S.U-1)//(2*S.U)+R2.halfprice(M,k)+R2.halfprice(M,j)

@lru_cache(100000)
def ONE(N,M,k,G):
    return Geometry(Improved(N,M,k,k,k,k),G,2).near(1)
def advanced(B,G,j=None,special=None):
    N=B.N;M=B.M
    k=B.lower();j=j or k
    region=projected(N,M,G)
    if not region:return -1
    V,D=region
    p=PNEW[k];q=PNEW[j]
    base=basecost(N,M,B.K,q)
    e=p-comb(k-1,2)
    extra=e*ONE(N,M,k,G)+integrated(M,D,k,j)
    if j>k:
        extra+=max(0,q-comb(j-1,2)-e)*ONE(N,M,j,G)
        if special is None:
            assert j<=B.H
            special=comb(M-1,2)-comb(M-1-B.V,2)-(M-2)
            if B.branch==2:special+=M-2
        extra+=(q-p)*special
    if B.branch==2:extra+=2*q
    return 4*((V+extra-base)//q+2)+1

def deep(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=(INF,0,'skip')
    if level>0 and B.lower() in PNEW:
        q=advanced(B,G)
        if B.H>B.lower() and B.H in PNEW:
            q=min(q,advanced(B,G,B.H))
        if q<G.D:old=((q+B.budget4())//4+1,0,'exact')
        if early is not None and old[0]<=early:return old
    return min(old,slices(B,G,limit,level,refined,dbg,early))
verifier.estimate=deep

if __name__=='__main__':
    args=[int(x)for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for line in open('sample160.log'):
            p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
            if B.lower()<8:continue
            v,t,form=deep(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,ONE(B.N,B.M,B.lower(),G),flush=True)
