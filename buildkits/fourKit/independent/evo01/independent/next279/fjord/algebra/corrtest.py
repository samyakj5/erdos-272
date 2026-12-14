from certplus import *
if '--side' in sys.argv:
    from accel_corr import *
else:
    from corr import *
from toll import charged as star

@lru_cache(3000)
def gain(B):
    if B.through or B.U<4:return 0
    full=sum(bound_regular((B.N-1)//d+1,B.K) for d in range(2,(B.N-1)//2+1))
    return B.M-2+full-regloss(B.N,B.M,B.K)+(1 if B.K>=3 else 0)
@lru_cache(30000)
def short(B,t):
    M=B.M;k=B.U
    if B.through or k<4:return B.cost(t)
    r=k-2
    val=0
    if B.H<=k:
        val=(1+r)*star(M,t,k)-k*r*(r+1)//2
    if B.V>B.K:
        val=max(val,star(M,t,B.V)+r*star(M,t,k-1)-(k-1)*r*(r+1)//2)
    return min(B.cost(t),val)
def narest(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    C=raytable(B.M)
    X=Geometry(B,G,level)
    k=B.lower();M=B.M
    best=(B.cost(1),1,'fixed')
    if k<4:return best
    w=u=u2=0
    for t in range(1,min((k-2)//3+1,limit)+1):
        m=X.near(t-1)
        w+=m;u+=(k-2*t)*m;u2+=(2*t-1)*m
        cap=star(M,t,B.U-1 if B.through and B.H>B.U else B.U)
        high=cap if B.through else star(M,t,B.V)
        ag=(M-1)*cap+(0 if B.through else high)
        ordinary=(min(B.cost(t),ag//k)+w)//t
        through=(short(B,t)+w)//t
        pair=min(ordinary,max(through,ordinary-gain(B)))
        pair2=(X.outside*cap+high-cap+u2)//(t*t)
        best=min(best,(pair,t,'pair'),(pair2,t,'double'))
        if early is not None and best[0]<=early:return best
        if not dbg and m>=best[0] and t>=max(5,best[1]+2):break
        err=C.refined(k,t) if refined and level>=1 else t*C.event(k)
        for j in (0,1):
            L=k-1-t+j*(t-1)
            out=min(G.hi*M**4//4, (max(0,G.hi-1)*cap**2+high**2)*L*L)
            root=ceilroot(min(X.main,X.inside+out))+err
            cauchy=(root+(u if j else (k-1-t)*w))//(t*(k-1-t))
            best=min(best,(cauchy,t,'far'+str(j)))
        if dbg:print('t',t,'near',m,'costs',pair,pair2,cauchy,'best',best)
    return best
verifier.estimate=narest

if __name__=='__main__':
 args=list(map(int,[x for x in sys.argv if x.isdigit()]))
 test_range(*args[:2],ks=[(k,k) for k in args[2:]] or None,maximum=60000)
