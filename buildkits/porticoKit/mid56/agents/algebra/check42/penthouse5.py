"""Threshold six with exceptional families of size five."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from turrets import quota,reserve5
from arcades5 import *
@cache
def plain6(n,c,p,h,q,t,a,b):
    unit,col=ordinary(n,a,b)
    dp=[0]*n
    for l in range(n-2,-1,-1):
        for j in range(n-2,l,-1):
            if dp[j]<dp[j+1]:dp[j]=dp[j+1]
        dp[l]=dp[l+1]
        base=0
        for r,z in enumerate(col[l],l+1):
            base-=4*z+3*unit*t*pairs(l,r,c)
            if l<=p<=r and r-l>=5 and (r-l+1>=h or l<=c<=r):
                base+=12*unit*q
            dp[r]+=base
    return max(dp)//(3*unit)

def crt6(n,h,q,t,c,p):
    G=defaultdict(int)
    for d in range(2,(n-1)//5+1):
        rate=Fraction(int(d in PRIMES))
        for j in range(d):
            m=c%d==j
            G[d,j]=get(1+(n-1-j)//d,h,q,t if m else 0,c//d if m else -1,rate,(p-j)//d,(p-j+d-1)//d)
    # The indexing convention of lift also permits steps not in use, assigned zero above.
    return max(plain6(n,c,p,h,q,t,a,b)+lift(n,G,a,b)for a,b in product(range(2),range(3)))

def trial(n,H,mode):
    h=max(6,H)
    q=comb(h-1,2);t=q-10
    W=rfee(h,q,t)
    B=4*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n)-price(n,EXACT[h]))
    if H==5:
        reserve=(4*q-16)*n+16*(2*((n-1)//4))
    else:reserve=reserve5(n,q,quota(n))
    if mode=='separate':
        reserve=min(reserve,(4*q)*((n-1)//4 if H>5 else min(n,21)))
    L=0;low=10**5
    for c in range((n+1)//2)if t else [0]:
        d=comb(n-1,2)-c//2-(n-1-c)//2-c
        val=B-t*d-sum(W(c//g,(n-1-c)//g)for g in range(1,n))
        for p in range(n)if t else range((n+1)//2):
            A=val-bill6(n,h,q,t,c,p)
            if A<=reserve:
                L+=1
                A=max(A,val-crt6(n,h,q,t,c,p))
            low=min(low,A-reserve)
            if low<=0:return low,L,c,p
    return low,L
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=1:raise ValueError("Use assertions and no arguments.")
    T=monotonic()
    done=0
    for h,lo,hi in [(5,18,29),(6,30,30),(7,31,39),(8,40,49),(9,50,59)]:
        for n in range(lo,hi+1):
            u=trial(n,h,'all')
            print('PASS' if u[0]>0 else 'FAIL',n,h,u,round(monotonic()-T,2),flush=True)
            assert u[0]>0
            done+=1
            ncell.cache_clear()
            ordinary.cache_clear()
    print('Verified',done,round(monotonic()-T,2))
