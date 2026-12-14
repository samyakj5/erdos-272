"""Use the nearest-hit and per-grid prices simultaneously."""
from contour import *
from time import perf_counter
import lensgrid,arc as ar,cavity as cv
@lru_cache(200000)
def skyline(B,G):
    X=Geometry(B,G)
    k=B.K;M=B.M;L=B.lower();a=min(X.A,X.T)
    E=inner_data(a,G.hi,G.hz,G.he,X.mid)
    if not E:return INF
    best=[INF]*len(E)
    w=0
    for t in range(1,min(4,(L-2)//3+1)+1):
        w+=X.near(t-1)
        U=star(M,t,k)
        V=star(M,t,B.V)
        rates=gapbound(M,L,t,a,G.hi,G.hz,G.he)
        for m,area,cap in E:
            sub=(m+1)*max(0,M-B.V-1-cap)+(k-1)*comb(min(m,2*M//25)+1,2)
            val=(V+m*U-sub+min(area,rates[m])+w)//t
            best[m]=min(best[m],val)
        if max(best)<=(G.minimum(B.N)+B.budget4())//4:break
    return max(best)
def fused(B,G,goal,level=2,limit=8,dbg=False):
    raw=skyline(B,G)
    if raw<=goal:return (raw,0,'spacing')
    def project(B,L,allow):return sum(stepcosts(B,G,L,allow))
    saved=ar.subtract
    def alt(B,X,L,W,upper,given,goal,dbg=False):
        return saved(B,X,L,W,min(upper,raw-given),given,goal,dbg)
    ar.gridloss=project
    ar.subtract=alt
    try:return lensgrid.powerful(B,G,goal,level,limit,dbg)
    finally:ar.gridloss=cv.gridloss;ar.subtract=saved
def fastest(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//3))//4)
    if level and G.hi<=12:
        v=crevice(B,G,level,dbg)
        if v[0]<=goal:return v
    rank=trio.priced(B,G,level,limit,dbg)
    if rank[0]<=goal:return rank
    old=min(rank,launch(B,G,limit,level,refined,dbg,early))
    if not level or old[0]<=goal:return old
    v=min(old,tariff.newer(B,G,goal,level,limit,dbg))
    if v[0]<=goal:return v
    return min(v,fused(B,G,goal,level,limit,dbg))
verifier.estimate=fastest
if __name__=='__main__':
    r=march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
