from corrtest import *
from collections import Counter
from dataclasses import dataclass
@lru_cache(20000)
def cover_two(M,k,h,t,j,u,v):
    a=u-j; b=v-j
    assert min(a,b,j)>0
    base=(j-1)*star(M,t,k)+star(M,t,h)-k*j*(j-1)//2
    return base+min(a*star(M,t,b)-b*a*(a+2*j-1)//2,
                    b*star(M,t,a)-a*b*(b+2*j-1)//2)
@dataclass(frozen=True)
class Witness(Improved):
    branch: int = 0
    def lower(self):
        return self.K+int(self.branch==2)
    @lru_cache(100000)
    def cost(self,t):
        M=self.M;k=self.U;h=self.V
        base=super().cost(t)
        if self.branch==1:
            q=max([cover_two(M,k,h,t,j,k,k)-t*gain(self) for j in range(2,k-1)]
                  +[cover_two(M,k,h,t,j,k-1,k) for j in range(1,k-1)])
        else:
            q=cover_two(M,k,h,t,1,k,k)
        return min(q,base)
    @lru_cache(8000)
    def budget4(self):
        full=super().budget4()
        if self.branch!=2:return full
        M=self.M;k=self.K
        cost=M-sum(max(0,min(k,1+(self.N-1)//d-k+1)-2) for d in range(2,(self.N-1)//(k-1)+1))
        return full+4*(gain(self)-cost)

# branch 1 covers either a short row or an intermediate k-row intersection
# branch 2 covers all remaining cases, matroid-free packing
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
            cauchy=(root+(u if j else (k-1-t)*w))//(t*(k-1-t))
            best=min(best,(cauchy,t,'far'+str(j)))
            if early is not None and best[0]<=early:return best
        if dbg:print('t',t,'near',m,'costs',pair,pair2,cauchy,'best',best)
    return best
verifier.estimate=estimates
def both(n,k,h,d,of,fr,pf=0,dbg=False):
 G=makegeo(n,d,of,fr,pf)
 if G is None:return (-10,)
 vals=[]
 for mode in (1,2):
    b=Witness(n,n,k,k,h,h,False,mode)
    m,t,r=estimates(b,G,dbg=dbg)
    goal=(G.D+b.budget4())//4
    vals.append(((m-goal)/n**2,k,h,d,of,fr,pf,t,r,mode))
 return max(vals)
if __name__=='__main__':
 for n,k,d,o,f,p in [(350,16,.17,.6,.6,.15),(350,15,.12,.4,.8,.15),(300,15,.19,.5,.8,.15),(200,13,.21,.6,.8,.4)]:
    print(both(n,k,k,d,o,f,p), both(n,k,min(2*k,2*n//25),d,o,f,p))
