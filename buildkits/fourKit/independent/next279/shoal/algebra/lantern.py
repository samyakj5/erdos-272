from trio import *
import arc as _arc
import cavity as _cavity

@lru_cache(20000)
def hard(B,t):
    M=B.M;k=B.K;h=B.V
    c=star(M,t,k)
    z=star(M,t,h)
    r=k-int(B.H>k)
    # Interior intersections.
    terms=[rawcover(M,k,B.H,h,t,j,k,k)for j in range(3,k-2)]
    # Common set of size k-2, and a witness meeting it partially.
    j=k-2
    for b in range(1,j):
        v=z+(b-1)*star(M,t,r)-r*comb(b,2)+(j-b)*star(M,t,k-b)-(k-b)*(comb(j,2)-comb(b,2))
        terms.append(v+2*star(M,t,2)-2*(2*j+1))
    # Two cores supported by two members each.
    for u in (k-2,k-1):
        for v in range(u,k):
            extra=((k-u)**2+(k-v)**2)*star(M,t,1)
            if u==k-2 and B.H<=k:
                terms.append(extra+min(u*star(M,t,v)-v*comb(u,2),v*star(M,t,u)-u*comb(v,2)))
            for j in (1,2):
                terms.append(extra+rawcover(M,k,B.H,h,t,j,u,v))
    return max(terms)

def other(B,G,X,near,few,goal,dbg=False):
    k=B.K;rho=bounty(X);M=B.M
    unit,reg=regularunits(B.N,M,k)
    m0=B.V if B.H>k else max(B.V,1+k*(k-1))
    q=taillimit(X)
    best=0
    price=gain(B)-k
    for mode in (2,k-2):
        m,extra=actual(M,k,B.H,mode)
        if mode==2 and B.H>k:m=min(m,M-k+B.V*((M-2)//(k-2)))
        r0=reg+extra
        for kind in (0,1):
            a=m if kind else min(m,m0)
            r=min(r0,a,reg if not kind else INF)
            used=[min(v,z+min(a-r,exception(M,k,i))) for i,(v,z) in enumerate(zip(near,few),1)]
            if mode==2 and used:used[0]=min(used[0],q)
            def bill(t):
                val=B.cost(t)
                if mode==k-2:val=min(val,rawcover(M,k,B.H,B.V,t,mode,k,k)-t*price)
                if kind:val=min(val,third(B,t))
                return val-rho
            W=[0]+list(accumulate(used))
            val=min((bill(t)+w)//t-unit+r for t,w in enumerate(W,1))
            if dbg:print('mode',mode,kind,'before',val-goal,flush=True)
            val=_arc.subtract(B,X,k+1,W,val,price+unit-r,goal,dbg)
            if dbg:print('after',val-goal,flush=True)
            best=max(best,val)
    return best

def powerful(B,G,goal,level=2,limit=8,dbg=False):
    k=B.K;L=B.lower()
    if k<7 or not level or B.through:return (INF,0,'branch')
    if B.branch==2:return _arc.arc(B,G,goal,level,limit,dbg)
    assert k==B.U and L==k
    X=Geometry(B,G,level)
    Y=Geometry(replace(B,branch=2),G,level)
    stop=min((k-2)//3+1,limit)
    near=[X.near(i)for i in range(1,stop)]
    W=[0]+list(accumulate(near))
    rho=bounty(X)
    p=gain(B)-k
    short=min((min(adjcost(B,t)-(B.M-2)-rho,B.cost(t)-rho)+w)//t for t,w in enumerate(W,1))
    heavy=min((min(hard(B,t)-t*p-rho,B.cost(t)-rho)+w)//t for t,w in enumerate(W,1))
    if B.H>k:
        U=Improved(B.N,B.M,k,k,B.H,B.V,True)
        Z=Geometry(U,G,level)
        A=max(0,S.m(B.N)-G.D//4+3)
        uc=seat_slots(B.M,B.N,k-1,B.V,A,G.hi,G.hz,B.M-G.lo,X.mid,min(X.A,X.T),B.H,k)
        R=star(B.M,2,B.V)+uc
        w=0
        for t in range(2,min((B.H-2)//3+1,limit)+1):
            if t>2:w+=Z.near(t-1)
            offcost=hard(B,t)-star(B.M,t,B.V)
            heavy=min(heavy,(t*R+2*(offcost+w-rho))//(2*t)-p)
    if dbg:print('base',short-goal,'heavy',heavy-goal)
    short=_arc.subtract(B,X,k,W,short,0,goal,dbg)
    heavy=_arc.subtract(B,X,k,W,heavy,p,goal,dbg)
    few=[Y.near(i)for i in range(1,stop)]
    rest=other(B,G,X,near,few,goal,dbg)
    if dbg:print('final',short-goal,heavy-goal,rest-goal)
    return max(short,heavy,rest),k,'branch'

def joined(B,G,goal,level=2,limit=8,dbg=False):
    _arc.gridloss=_cavity.cavity
    try:
        return powerful(B,G,goal,level,limit,dbg)
    finally:_arc.gridloss=_cavity.gridloss
