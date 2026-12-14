"""A sharper reserve for blocks of five-term members."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from arcades5 import *
@cache
def prices(q):
    t=q-10
    rates=[]
    for a in range(0,8,2):
        add={}
        for x in (-6,-4,-2,1,3,5,8,10,12):
            P={0,2,4,6,x}
            add[x]=max(0,4*(q-private(tuple(sorted(P))))-t*sum(1 for _ in missing({y-a for y in P}))-q-6)
        taxes=[]
        for g in(add,{x:w for x,w in add.items()if x%2==0},{x:w for x,w in add.items()if x!=-2}):
            taxes.append(sorted(g.values(),reverse=True))
        rates.append(taxes)
    return rates
@cache
def reserve5(n,q,rich):
    sets=prices(q)
    T=[]
    for r in range(1,n-3):
        all0=max(sum(S[0][:r])for S in sets)
        other=max(max(sum(S[1][:r]),sum(S[2][:r]))for S in sets)
        T.append(((q+6)*r+all0,(q+6)*r+other))
    layers=[]
    for h in range(rich+1):
        dp=[0]*n
        for u in range(4,n):
            dp[u]=dp[u-1]
            for r,(v,w)in enumerate(T[:u-3],1):
                dp[u]=max(dp[u],w+dp[u-r-3])
                if h:dp[u]=max(dp[u],v+layers[-1][u-r-3])
        layers.append(dp)
    return layers[-1][-1]
def quota(n):
    # If both regular extensions occur, their union has length six.
    # The rich steps d are even. d and 2d cannot coexist.
    D=(n-1)//10
    return max(mask.bit_count()for mask in range(1<<D)if all(not (mask>>(d-1)&mask>>(2*d-1)&1)for d in range(1,D//2+1)))
if __name__=='__main__':
    for n,q in [(30,10),(39,15),(49,21),(59,28)]:
        print(n,q,quota(n),reserve5(n,q,quota(n)))
