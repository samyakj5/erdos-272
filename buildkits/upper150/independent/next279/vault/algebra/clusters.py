"""Count the members of the smaller size in the second alternative of structured.md."""
from focused import *
U0=1000000
@lru_cache(10000)
def triple_packing(M,k,t,mode):
    # mode 0 counts all singletons f<t. Modes 1 and 2 pay t^mode-f^mode.
    assert t>=2 and k>=3*(t-1)+2
    D=(M-1)//(k-t)
    weights=[0]*(D+1)
    for d in range(D,0,-1):
        for f in range(1,t):
            L=k-f
            if (L-1)*d>=M:continue
            bill=U0*(t**mode-f**mode if mode else 1)
            bill-=sum(weights[d*r]*(L-2*r) for r in range(2,min(D//d,(L-1)//2)+1))
            weights[d]=max(weights[d],(bill+L-3)//(L-2))
    return sum((M-2*d)*weights[d] for d in range(1,D+1))//U0

def multi(X):
    b=X.B;g=X.G;k=b.K;M=b.M
    best=max(M-2+k+1,(k+1)*(M//(k-1)))
    crop=isqrt(2*g.hz)
    if min(X.A,X.T)>crop+X.mid+(M-1)//(k-2):
        sec=max(2*X.mid+1,g.hi+crop+1)
        best=min(best,max(5*(k+1),2*sec+k))
    return best

def second_price(B,G,rep,w):
    N=B.N;M=B.M;k=B.K;j=k+1;q=S.Q[j]
    region=projected(N,M,G)
    if not region:return -1
    V,D=region
    fixed=(M-2)//(k-2)
    small=rep+fixed*(B.V if B.H>k else max(k*k,B.V+(k-1)**2))
    L=k-1
    e=S.Q[k]-comb(L,2)+L//2
    e2=q-comb(k,2)+k//2
    W=Geometry(Improved(N,M,j,j,j,j),G,2).near(1)
    extra=e*w+max(0,e2-e)*W+mixedcharges(M,k,j,D)+(q-S.Q[k])*small
    return 4*((V+extra-basecost(N,M,k,q))//q+2)+1

def clusters(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=focused(B,G,limit,level,refined,dbg,early)
    if early is not None and old[0]<=early:return old
    k=B.K;M=B.M
    if k<7 or B.branch!=1:return old
    X=Geometry(B,G,level)
    Y=Geometry(replace(B,branch=2),G,level)
    rep=multi(X)
    wp=ws=w2=wa=wb=0
    heavy=light=old
    stop=min((k-2)//3+1,limit)
    for t in range(1,stop+1):
        if t>1:
            v=X.near(t-1)
            y=Y.near(t-1)
            z=min(v,y+rep+min(chosen_singles(M,k,t-1),triple_packing(M,k,t,0)))
            wp+=v;ws+=z;w2+=(2*t-1)*z
            wa+=y;wb+=(2*t-1)*y
            if t==2 and k>=12 and level>0:
                q=second_price(B,G,rep,z)
                if q<G.D:light=min(light,((q+B.budget4())//4+1,0,'clusterprice'))
            r1=min(ws,wa+(t-1)*rep+triple_packing(M,k,t,1))
            r2=min(w2,wb+(t*t-1)*rep+triple_packing(M,k,t,2))
        else:r1=r2=0
        heavy=min(heavy,((full_power(B,t)+wp)//t,t,'power'))
        light=min(light,((B.cost(t)+r1)//t,t,'pack'))
        cap=star(M,t,k)
        ext=G.hi*cap+(star(M,t,B.V)-cap if G.hi else 0)
        edge=G.hz*star(M,t,1)//(k-1-t)
        light=min(light,((ext+edge+r2)//(t*t),t,'packedge'))
        if dbg:print('pack',t,rep,r1,r2,heavy,light)
        if early is not None and max(heavy,light)[0]<=early:return max(heavy,light)
    return max(heavy,light)

verifier.estimate=clusters
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for B,G in failed14():
            print(B,G.minimum(B.N),(B.budget4()+G.minimum(B.N))//4,clusters(B,G))
