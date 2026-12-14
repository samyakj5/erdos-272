from witnesses import *

@dataclass(frozen=True)
class Twin(Witness):
    @lru_cache(60000)
    def cost(self,t):
        M=self.M;k=self.U;h=self.V
        base=Improved.cost(self,t)
        if self.branch==1:
            val=max(
                [cover_two(M,k,h,t,j,k,k)-t*gain(self) for j in range(2,k-1)]
                +[cover_two(M,k,h,t,j,k-1,k)-t*(gain(self)-1) for j in range(1,k-1)]
                +[cover_two(M,k,h,t,j,k-2,k) for j in range(1,k-2)]
                +[cover_two(M,k,h,t,j,k-1,k-1)-t*shortgain(self) for j in range(2,k-1)])
        else:
            val=max(cover_two(M,k,h,t,j,k,k) for j in (1,k-1))
        return min(val,base)
@lru_cache(6000)
def shortgain(B):
    k=B.U
    # All short rows length k−1, and contain c and c'.
    return max(0,gain(B)-(B.M-2)-max(sum(max(0,k-1-g//d) for d in div[g]) for g in range(1,B.M)))
def verify(N,M,kmax,hmax,minimum=2,maximum=100000,full=False):
    if not __debug__:raise RuntimeError('Assertions required')
    st=perf_counter()
    total=0
    failures=[]
    worst=(0,)
    for k in range(minimum,kmax+1):
        assert k<=hmax<=2*M//25
        bands=[Improved(N,M,k,k,k,hmax,False)] if k<=6 else [Twin(N,M,k,k,k,hmax,False,mode) for mode in (1,2)]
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
