"""An ordered concentration bound on residues when the fringe has size at most two."""
from turn import *
from slim import slim
if '--boost' in sys.argv:import reactor
def tighter(M,k,N,d,A,T,o,z,D):
    # All rows with ≤2 labels. Core of at least L=k−2.
    L=k-2
    r=max(0,(L-5)*d+2-o)
    u=max(0,N-o-4*d+1)
    v=max(0,(L-4)*d+1-o)
    if o<=(L-5)*d and min(A,T)>=2*d-1 and (A-2*d+2)*(T-2*d+2)>z:
        v=max(v,(L-2)*d+1-o)
    return min(ecap(N,M,2,k,d,D),active(o+max(r,min(u,v)),o,z,M))
@lru_cache(180000)
def nested(M,k,d,e,p):
    b=(M-1)//d+1;L=k-2
    w=min(b,(e+2*d-2)//d)
    def widths(eps):
        T=sum(phi[r] for r in range(2,4) if d%r==0)
        v=min(b//(L-3),(b+(4 if T else 0))//(L-1))
        g=min(M//(L-3),(M+4*T)//(L-1),v*d)
        return v,g
    v,g=widths(0);j=(b-1)//(L-1)
    main=min(e*v,(e*v+p)//2,e+p//2+j*w+2*v)
    # Outside largest core, but pointing into it.
    double=max(w*v, 2*v+max(g,2*v))
    if d<=2:double=0
    sub=min((d-1)*w*v,w*g,double+max(2*w*v,8*v+2*g))
    def base(Lcap,m,d,sub):
        if d<=1:return Lcap
        return min(Lcap*d,sub+max(Lcap,min(3,d)*min(m+2*v,Lcap),min(d*6*v,18*v+2*g)))
    return base(main,w*v,d,sub)
def new(X,printdbg=False):
    B=X.B;G=X.G;k=B.lower();M=B.M
    end=(M-1)//(k-3)
    if '--boost' in sys.argv:
        a=reactor.pergrid(X,1)
        b=reactor.pergrid(X,2)
    else:
        a=[0]+[sharp.more(X,1,d) for d in range(1,(M-1)//(k-2)+1)]
        b=[0]+[sharp.more(X,2,d)for d in range(1,end+1)]
    r=0
    for d in range(1,end+1):
        e=tighter(M,k,B.N,d,X.A,X.T,G.hi,G.hz,G.D)
        p=a[d] if d<len(a) else 0
        best=min(nested(M,k,d,e,p),slim(M,k,2,d,e))
        ans=min(b[d],best)
        if printdbg:print(d,e,p,b[d],best,max(0,b[d]-best))
        r+=ans
    assert sum(b[1:])>=r
    return r
standard=Geometry.near
@lru_cache(68000)
def compress(B,G):
    return new(Geometry(B,G,2))
def replace_near(X,s):
    if s!=2 or not X.level or X.B.lower()<8:return standard(X,s)
    return compress(X.B,X.G)
if __name__=='__main__':
    from summ import loadcase
    for fn in sys.argv[1:]:
        if fn.startswith('--'):continue
        for B,G in loadcase(fn):
            X=Geometry(B,G);r=new(X,'--show' in sys.argv)
            print(B.N,B.K,B.H,B.branch,int(B.pair),'orig',X.near(2),'impr',r,'saved',X.near(2)-r,flush=True)
