"""Short-avoider trials below 300. Run with N M [minimum_k maximum_k [maximum_h]]."""
from detailed import *
from hcap import hcap
import strong as S
S.Q[12]=78
@lru_cache(80000)
def off(M,k,j,u,v,t):
    a=u-j;b=v-j;r=k-1
    return (j-1)*star(M,t,r)-r*j*(j-1)//2+min(a*star(M,t,b)-b*a*(a+2*j-1)//2,
             b*star(M,t,a)-a*b*(b+2*j-1)//2)

@dataclass(frozen=True)
class Joint(Twin):
    @lru_cache(10000)
    def cost(self,t):
        M=self.M;k=self.U;h=self.V
        base=super().cost(t)
        if self.H<=k:return base
        if self.branch==1:
            val=max(
                [off(M,k,j,k,k,t)-t*gain(self) for j in range(2,k-1)]
                +[off(M,k,j,k-1,k,t)-t*(gain(self)-1) for j in range(1,k-1)]
                +[off(M,k,j,k-2,k,t) for j in range(1,k-2)]
                +[off(M,k,j,k-1,k-1,t)-t*shortgain(self) for j in range(2,k-1)])
        else:
            val=max(off(M,k,j,k,k,t) for j in (1,k-1))
        return min(base,star(M,t,h)+val)

old_near=Geometry.near
def near(self,s):
    v=old_near(self,s)
    if s==1 and self.B.lower()>=6:
        n=self.B.N;m=self.B.M
        d=S.m(m)-max(0,S.m(n)-self.G.D//4+3)
        if d>=0:v=min(v,S.one_label(m,self.B.lower(),d))
    return v
Geometry.near=near

def joint(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    val=counts(B,G,limit,level,refined,dbg,early)
    if level==0 or (early is not None and val[0]<=early):return val
    q=G.D
    if B.K>=12:q=min(q,s_cap(B.N,B.M,B.K,G))
    if B.H>B.K and B.H>=13:
        j=min(B.H,16)
        W1=Geometry(Improved(B.N,B.M,j,j,j,j),G,2).near(1)
        q=min(q,hcap(B.N,B.M,B.K,j,B.V,G,W1))
    if q<G.D:val=min(val,((q+B.budget4())//4+1,0,'qbound'))
    return val
verifier.estimate=joint

def trial(N,M,minimum=7,maximum=14,hmax=15,limit=150000,one=None,br=None):
    assert __debug__ and 150<=N<=M<=299 and 5<=minimum<=maximum<=hmax<=min(2*N//25,17)
    total=0
    failures=[]
    st=perf_counter()
    for k in range(minimum,maximum+1):
        for branch in (1,2) if br is None else (br,):
            bounds=[]
            if one is not None:
                bounds=[(one,one)]
            elif branch==2:
                bounds=[(k,hmax)]
            elif k<=8:
                bounds=[(k,k+2),(k+3,hmax)]
            else:
                bounds=[(k,k),(k+1,k+2),(k+3,hmax)]
            for h,v in bounds:
                if h>hmax:continue
                B=Joint(N,M,k,k,h,min(v,hmax),False,branch)
                stats,f=verifier.prove(B,maxboxes=limit)
                total+=stats['boxes']
                print(B,stats['boxes'],f,round(perf_counter()-st,2),flush=True)
                if f is not None:failures.append((B,f))
    print('Trial',N,M,total,len(failures),'failures',round(perf_counter()-st,2),flush=True)
    return total,failures
if __name__=='__main__':
    trial(*[int(x) for x in sys.argv if x.isdigit()])
