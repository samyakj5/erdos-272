"""Use internal exceptions, private labels and one large class per spacing."""
from cellfight import *
def lowQ(a,z,e):
    Q=a-1
    while Q>0 and Q*Q>e and (a-Q)*(a*Q-e)<=Q*z:Q-=1
    if Q*Q<=e or Q<=0:return 0
    return Q
def gaprates(M,L,t,a,o,z,e,Q,special=True,dbg=False):
    # All anchor gaps from 2 through 2Q-2. At least one term left and one right.
    ret=[]
    for g in range(2,min(M,2*Q-1)):
        l=max(1,g+1-Q)
        if l*(g-l)>e:break
        u=g//2
        if u*(g-u)>e:
            u=(g-ceilroot(g*g-4*e))//2
        h=min(g+1-2*l,2*(u-l+1))
        ell=max(1,L-1-(M-1)//g)
        x=a-l;y=a-g+l
        prod=x*y
        if prod>z:
            v=x+y-ceilroot(4*(prod-z))
        else:v=M
        D=min(M-1-g,o+v)
        raw=min(D,t*(D//ell))
        if special and y>g and prod>=2*z:
            n=max(4,2+(M-1-y)//g)
            short=max(0,L-n)
            if short>0:raw=min(raw,(t*o)//min(t,short))
        cap=min(raw,t*((D+2*g-2)//g+isqrt(D)))
        ret.append((g,h,raw,cap,D))
        if dbg:print('     gap',g,h,raw,cap,D)
    return ret
@lru_cache(100000)
def gapbound(M,L,t,a,o,z,e,special=True):
    Q=lowQ(a,z,e)
    if Q<=0:return ()
    rates=gaprates(M,L,t,a,o,z,e,Q,special)
    R=holes(a,z,e)
    ans=[]
    for m,h in enumerate(R):
        pairs=[]
        for g,c,raw,cap,D in rates[m:]:
            count=min(c,g-1-m)
            pairs.append((raw,1))
            if count>1:pairs.append((cap,count-1))
        b=0
        for p,i in sorted(pairs,reverse=True):
            b+=min(h,i)*p
            h-=i
            if h<=0:break
        ans.append(b)
    return tuple(ans)
def spacing(X,t,early=0,dbg=False,sec=True):
    B=X.B;G=X.G
    a=min(X.A,X.T);o=G.hi;M=B.M;k=B.K
    E=inner_data(a,o,G.hz,G.he,X.mid)
    if not E:return INF
    P=holes(a,G.hz,G.he)
    U=star(M,t,k);V=star(M,t,B.V)
    assert len(E)==len(P)
    best=early
    rates=gapbound(M,B.lower(),t,a,o,G.hz,G.he,sec)
    for m,v,cap in E:
        h=P[m]
        base=V+m*U-(m+1)*max(0,M-B.V-1-cap)-(k-1)*comb(min(m,2*M//25)+1,2)
        old=min(v,rates[m])
        if base+old<=best:continue
        if dbg:print('   spacing',m,h,base,v,old,base+old)
        best=max(best,base+old)
        if early and best>early:return INF
    return best
def spacing_try(B,G,early=None,dbg=False):
    X=Geometry(B,G,2)
    old=(INF,0,'')
    pre=X.near(1)
    for t in [2,1,3]:
        if t==3 and B.lower()<8:continue
        r=pre if t==2 else 0 if t==1 else pre+X.near(2)
        goal=t*early-r if early is not None else 0
        if goal<0:continue
        v=spacing(X,t,goal,dbg)
        old=min(old,((v+r)//t,t,'spacing'))
        if early is not None and old[0]<=early:return old
    return old
def new(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=launch(B,G,limit,level,refined,dbg,early)
    if not level or (early is not None and old[0]<=early):return old
    return min(old,spacing_try(B,G,early,dbg))
verifier.estimate=new
if __name__=='__main__':
 if '--test' in sys.argv:
    for fn in ['c160','c184','c210','k7/151']:
     for B,G in logs('../tests/'+fn+'.log'):
        q=(G.minimum(B.N)+B.budget4())//4
        v,t,l=spacing_try(B,G,dbg='--debug' in sys.argv)
        print(B.N,B.K,B.H,B.branch,int(B.pair),G.hi,G.hz,G.he,q,min(9999,v-q),t,flush=True)
 else:run()
