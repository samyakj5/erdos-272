"""Divisor costs at the ears of the ordinary union and on the common grid terms."""
from hazelnut import *
import flank as fk, pinecone, hickory
origcore=fk.core
@lru_cache(250000)
def covered(n,V,j,d,D,o,z,R):
    a=d*D+1-o
    if min(a,R)<=0 or a*R<=z:return 0
    x,y=sorted((a,R))
    t=z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z))
    gap=n-d*D-R
    if gap<1:return 0
    cap=profile(n,(gap+1)//2,o+t)
    return max(origcore(n,V,j,d,D,o,z,R),sum(max(0,n-1-V-i-cap)for i in range(j)))
fk.core=covered
fk.bound.cache_clear()
def costs(B,G,L,allow):
    n=B.N;k=B.K;V=B.V
    X=Geometry(B,G);R=max(0,min(X.A,X.T)-X.mid)
    lo,T=fk.base(n,k,V,L,tuple(allow))
    if len(allow)>=2:
        rates=trellis.direct(n,2,L,10)
        C=lambda q:q*(n-2)-comb(q,2)+rates[q]
        T=tuple(max(t,allow[1]-C(V)-(j-1)*C(k)+k*comb(j,2)-j*(L-4))for j,t in enumerate(T,1))
    o=G.hi;z=G.hz
    return [0,0]+[fk.bound(n,k,V,L,d,o,z,R,lo,T)for d in range(2,(n-1)//(L-1)+1)]
for mod in (stitch,acacia,pinecone,hickory):mod.stepcosts=costs
