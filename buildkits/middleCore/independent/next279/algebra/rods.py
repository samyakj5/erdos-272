"""Branch 2 with the total k-member count and an overlap split."""
from economy import *
@dataclass(frozen=True)
class Slender(Joint):
    pair:bool=False
    @lru_cache(7000)
    def cost(self,t):
        val=super().cost(t)
        if self.branch!=2 or not self.pair:return val
        M=self.M;k=self.K;h=self.V
        z=cover_two(M,k,h,t,k-1,k,k)
        if self.H>k:z=min(z,star(M,t,h)+off(M,k,k-1,k,k,t))
        return min(val,z)
    @lru_cache(7000)
    def budget4(self):
        val=super().budget4()
        if self.branch!=2:return val
        M=self.M;N=self.N;k=self.K
        full=sum(min(2,2+(N-1)//d-k)for d in range(2,(N-1)//(k-1)+1))
        if self.pair:r=M
        else:
            r=(M-1)//(k-1) if self.V>k else 0
            if self.H<=k:r=max(r,k*(k-1)+1)
        return val+4*(full+max(0,M-r))

def survey(N,M,ka,kb,hmax=11,limit=20000,solo=0,only=0):
    st=perf_counter();total=failed=0
    for k in range(ka,kb+1):
      for br,pr in [(1,False),(2,False),(2,True)]:
       if only and br!=only:continue
       for h,v in [(k,k)]+[(x,min(hmax,x+1-solo))for x in range(k+1,hmax+1,2-solo)]:
        B=Slender(N,M,k,k,h,v,False,br,pr)
        s,f=verifier.prove(B,maxboxes=limit)
        total+=s['boxes'];failed+=int(f is not None)
        print(B,s['boxes'],f,round(perf_counter()-st,2),flush=True)
    print('Trial',N,M,ka,kb,hmax,total,failed,round(perf_counter()-st,2),flush=True)
    return total,failed
if __name__=='__main__':survey(*[int(x)for x in sys.argv if x.isdigit()])
