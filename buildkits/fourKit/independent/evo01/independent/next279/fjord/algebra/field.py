"""Control the average omitted tail size in the central hole."""
from pivot import *

@lru_cache(300000)
def inner_data(a,o,z,e,mid):
    Q=a-1
    while Q>0 and Q*Q>e and (a-Q)*(a*Q-e)<=Q*z:Q-=1
    if Q*Q<=e or Q<=0:return ()
    mmax=2*Q-ceilroot(4*(Q*Q-e))
    ret=[]
    for m in range(mmax+1):
        h=e-m*Q+m*m//4
        d=a-1-m-isqrt(h)
        if not h:v=0
        elif d>0 and d*d>z:v=h*(o+2*d)-isqrt(4*h*h*(d*d-z))
        elif a>m+1:v=h*o+2*h*z//(a-1-m)
        else:return ()
        d=a-max(m,mid)
        cap=INF
        if d>0 and d*d>z:
            cap=(o+2*d-ceilroot(4*(d*d-z)))*capray(m+mid)
        ret.append((m,v,cap))
    return tuple(ret)

def raysweep(X,t):
    B=X.B;G=X.G
    E=inner_data(min(X.A,X.T),G.hi,G.hz,G.he,X.mid)
    if not E:return INF
    n=B.M;k=B.K
    unit=star(n,t,k)
    return star(n,t,B.V)+max(m*unit+v-(m+1)*max(0,n-B.V-1-cap)-(k-1)*comb(min(m,2*n//25)+1,2) for m,v,cap in E)

def field(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    X=Geometry(B,G,level)
    best=(INF,0,'skip')
    w=0
    for t in range(1,min((B.lower()-2)//3+1,limit)+1):
        v=raysweep(X,t)
        if v==INF:break
        if t>1:w+=X.near(t-1)
        best=min(best,((v+w)//t,t,'field'))
        if early is not None and best[0]<=early:return best
    return min(best,pivot(B,G,limit,level,refined,dbg,early))
verifier.estimate=field
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:survey(*args)
    else:
      for fn in ['pivot7.log']:
       for line in open(fn):
        if 'Geo(' not in line:continue
        p=line.index(') ')+1;B=eval(line[:p]);i=line.index('Geo(');j=line.index(')',i)+1;G=eval(line[i:j])
        v,t,form=field(B,G)
        print(B.K,B.H,B.branch,B.pair,v-(B.budget4()+G.minimum(B.N))//4,t,form,G.he,G.hz)
