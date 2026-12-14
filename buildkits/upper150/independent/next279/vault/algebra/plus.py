"""Refinements over lower.py on shorter boards. No files from earlier certificates modified."""
import lower
from lower import *
from math import gcd
from functools import cache
from slim import slim
import verify_lower as verifier
from probe_lower import makegeo

@cache
def ideal_groups(g):
    ideals=[]
    ds=div[g]
    def visit(i,D,bd,sz):
        if i==len(ds):
            grp=[]
            for h in (1,*D):
                m=g//h
                p=sum(h*q in D for q in pr[m])
                if p:grp.append((h,p))
            ideals.append((tuple(grp),bd,sz))
            return
        u=ds[i]
        if all(u//p==1 or u//p in D for p in pr[u]):
            visit(i+1,D+[u],bd,sz+phi[u])
            visit(i+1,D,bd+int(len(pr[u])>=2),sz)
        else:visit(i+1,D,bd,sz)
    visit(0,[],0,0)
    return ideals

@cache
def rebate(h,t,r):
    v=[0]+list(accumulate(int(gcd(i,h)==1) for i in range(1,t+1)))
    return min(v[a]+v[r-a] for a in range(max(0,r-t),min(r,t)+1))

@lru_cache(50)
def pair_prices(M,t):
    P=[0]*M
    for g in range(2,M):
        val=0
        for grp,bd,sz in ideal_groups(g):
            c=bd*t-sz
            for h,p in grp:
                r=min(2*t,(M-1-g)//(g//h))
                c+=p*r-rebate(h,t,r)
            val=max(val,c)
        P[g]=val
    return [0]+list(accumulate(sorted(P[1:]+P[1:],reverse=True)))

def star(M,t,k):
    return (M-2)*k-k*(k-1)//2+pair_prices(M,t)[k] if t>1 else (M-2)*k-k*(k-1)//2

@dataclass(frozen=True)
class Improved(Band):
    @lru_cache(60000)
    def cost(self,t):
        k,h,M=self.U,self.V,self.M
        if self.through:
            r=k-1 if self.H>k else k
            return r*star(M,t,r)-r*r*(r-1)//2
        z=k*star(M,t,k)-k*k*(k-1)//2 if self.H<=k else 0
        if self.V>self.K:
            z=max(z,star(M,t,h)+(k-1)*star(M,t,k-1)-k*(k-1)**2//2)
        return z

def improved_estimate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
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
            cauchy=(root+(u if j else (k-1-t)*w))//(t*(k-1-t))
            best=min(best,(cauchy,t,'far'+str(j)))
            if early is not None and best[0]<=early:return best
        if dbg:print('t',t,'near',m,'costs',pair,pair2,cauchy,'best',best)
    return best

def test(n,k,h,d,of,fr,pf=0,dbg=False):
    G=makegeo(n,d,of,fr,pf)
    if G is None:return (-10,)
    def one(rooted):
        b=Improved(n,n,k,k,h,h,rooted)
        m,t,method=improved_estimate(b,G,dbg=dbg)
        return ((m-(b.budget4()+G.D)//4)/n**2,k,h,d,of,fr,pf,t,method,rooted)
    return min(one(False),one(True))

def sweep(n,ks,ds,ofs=(0,.5,1),fs=(1,.75),pfs=(0,),hs=None):
    vals=[]
    for k in ks:
        for h in hs if hs else (k,):
            if not k<=h<=2*n//25:continue
            for d in ds:
                for of in ofs:
                    for fr in fs:
                        for pf in pfs:
                            vals.append(test(n,k,h,d,of,fr,pf))
    print(n,max(vals),flush=True)
    return max(vals)
verifier.estimate=improved_estimate

if __name__=='__main__':
 for n,k in [(200,11),(350,15),(500,17),(550,18),(600,18),(650,19)]:
    print(test(n,k,k,.16,.5,.7),flush=True)
