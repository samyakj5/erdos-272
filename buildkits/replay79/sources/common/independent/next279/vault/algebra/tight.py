from twin import *
import lower
old_inside=joint_inside

def triangle(z):
    a=(isqrt(1+8*z)-1)//2
    return a*(a+1)*(2*a+1)//3+2*(a+1)*(z-a*(a+1)//2)

def precise(B,G):
    M=B.M; N=B.N
    r=M-G.lo;z=G.hz
    if N-G.hi<6:return old_inside(B,G)
    maxW2=G.hi*(2*M-G.hi-3)
    minW2=G.lo*(2*N-G.lo-3)
    p=2*r-3; q=6*minW2+4*G.lz
    v=triangle(G.lz)//G.lz if G.lz else 0
    if (p-v)*(p-3*v)<=q:
        val=v*((p-v)**2-q)
    else:
        # u is the ceiling of the real stationary point
        u=(2*p-isqrt(p*p+3*q)+2)//3
        val=u*max(0,(p-u+1)**2-q)
    B4=r*maxW2*maxW2+12*(r-1)*maxW2*z+(16*r-18)*z*z
    B4+=(z if val>=0 else G.lz)*val-2*G.lz**2*isqrt(G.lz)
    return min(old_inside(B,G),max(0,B4//4))

lower.joint_inside=precise
def estimates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if not isinstance(B,Witness):return narest(B,G,limit,level,refined,dbg,early)
    C=raytable(B.M)
    X=Geometry(B,G,level)
    k=B.lower();M=B.M
    best=(B.cost(1),1,'fixed')
    if k<4:return best
    w=u=u2=0
    for t in range(1,min((k-2)//3+1,limit)+1):
        m=X.near(t-1)
        w+=m;u+=(k-2*t)*m;u2+=(2*t-1)*m
        cap=star(M,t,B.U)
        high=star(M,t,B.V)
        ag=(M-1)*cap+high
        pair=(min(B.cost(t),ag//k)+w)//t
        pair2=(X.outside*cap+high-cap+u2)//(t*t)
        best=min(best,(pair,t,'pair'),(pair2,t,'double'))
        if early is not None and best[0]<=early:return best
        if not dbg and m>=best[0] and t>=max(5,best[1]+2):break
        err=C.refined(k,t) if refined and level>=1 else t*C.event(k)
        for j in (0,1):
            L=k-1-t+j*(t-1)
            out=min(G.hi*M**4//4, (max(0,G.hi-1)*cap**2+high**2)*L*L)
            root=ceilroot(min(X.main,X.inside+out))+err
            root=isqrt(root*root*M*(M-1)//(M*(M-1)+k*(k-1)**2))
            cauchy=(root+(u if j else (k-1-t)*w))//(t*(k-1-t))
            best=min(best,(cauchy,t,'far'+str(j)))
            if early is not None and best[0]<=early:return best
        if dbg:print('t',t,'near',m,'costs',pair,pair2,cauchy,'best',best)
    return best
verifier.estimate=estimates
def verify(N,M,kmax,hmax,minimum=2,maximum=100000,full=False):
    if not __debug__:raise RuntimeError('Assertions required')
    st=perf_counter()
    total=0
    failures=[]
    worst=(0,)
    for k in range(minimum,kmax+1):
        assert k<=hmax<=2*M//25
        if k<=6:
            h=min(hmax,max(2*k,M//25))
            bands=[Improved(N,M,k,k,k,h,False)]
            while h<hmax:
                bands.append(Improved(N,M,k,k,h+1,min(hmax,h+4),True))
                h+=4
        else:
            bands=[Twin(N,M,k,k,k,hmax,False,mode) for mode in (1,2)]
        for B in bands:
            stats,fail=verifier.prove(B,maxboxes=maximum)
            total+=stats['boxes']
            if stats['boxes']>worst[0]:worst=(stats['boxes'],B)
            if fail:failures.append((B,fail))
            if full or fail:print(B,stats['boxes'],fail,round(perf_counter()-st,2),flush=True)
    print(N,M,'k≤',kmax,'h≤',hmax,'total',total,'worst',worst,len(failures),'failures',round(perf_counter()-st,2),flush=True)
    return total,failures
if __name__=='__main__':
    args=list(map(int,[x for x in sys.argv if x.isdigit()]))
    verify(*args,full='--full' in sys.argv)
