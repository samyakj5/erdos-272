"""Locate the discounted central edge before its layer is charged."""
import orbit80 as prior
from orbit80 import *
from ray80 import rays as original
@lru_cache(400000)
def sharp(n,k,h,L,t,o,z,s,rows,rebate_value):
    R,O,basic=original(n,k,h,L,t,o,z,s,rows,rebate_value)
    K=max(h,L)
    F=rates(n,K,t)
    bonus=R-rates(n,L,t)[h-1]
    def pay(x,y,i):
        if x*y:
            return min(F[x]-F[x-1],F[y]-F[y-1],n-K+t)-i
        return INF
    for u,v,j,sv,b in rows:
        if b==0:b=j
        if h>k and b>1:bonus=min(bonus,F[k-1]-F[k-2]-1)
        bonus=min(bonus,pay(j-b,k-b,b),pay(u-j,v-j,j))
    return R,O,max(basic,bonus)
prior.rays=sharp
