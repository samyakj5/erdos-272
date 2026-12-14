from peel28 import *
@lru_cache(250000)
def wind(n,L,o,z,e,a):
 best=10**9
 for Q in range(a-isqrt(z),isqrt(e),-1):
    D=a-Q+1
    u=2*D-ceiling(4*(D*D-z))
    rmax=2*Q-ceiling(4*(Q*Q-e))
    val=0;group=0;worst=0
    for m in range(rmax+1):
        holes=e-m*Q+m*m//4
        d=a-min(m,Q-1)
        if d<=1:break
        worst=max(worst,capacity(n,L,d,o,z))
        group+=worst
        avg=min(u*holes,(z+u*u//4)*holes//(d-1))
        val=max(val,group+o*holes+avg)
        if val>=best:break
    else:
        best=min(best,val)
 return best
