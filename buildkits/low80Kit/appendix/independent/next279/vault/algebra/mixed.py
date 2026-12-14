from tight import *
prior_estimate=estimates
@lru_cache(40000)
def avoided(B,s):
    k=B.K
    assert B.H>k and not B.through and isinstance(B,Twin)
    old=(k-1)*star(B.M,s,k-1)-k*(k-1)**2//2
    return min(old,B.cost(s)-star(B.M,s,B.V))
def mixed(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    basic=prior_estimate(B,G,limit,level,refined,dbg,early)
    if not isinstance(B,Twin) or B.H<=B.K or (early is not None and basic[0]<=early):return basic
    X=Geometry(B,G,level)
    Y=Geometry(Improved(B.N,B.M,B.K,B.U,B.H,B.V,True),G,level)
    k=B.lower()
    best=basic
    xs=[0]
    ys=[0]
    for s in range(1,min((B.H-2)//3+1,limit)+1):
        ys.append(ys[-1]+Y.near(s-1))
        if s<=(k-2)//3+1:
            xs.append(xs[-1]+X.near(s-1))
        for t in range(1,min(s,len(xs))):
            first=star(B.M,t,B.V)+xs[t]
            second=avoided(B,s)+ys[s]-ys[t]
            q=(first*s+second*t)//(s*t)
            best=min(best,(q,s,'mix'+str(t)))
            if dbg:print('mix',t,s,q)
            if early is not None and best[0]<=early:return best
    return best
verifier.estimate=mixed
if __name__=='__main__':
 for n,k,h in [(330,11,17),(300,10,13),(300,11,14),(300,12,15),(300,13,16),(300,14,17)]:
    b=Twin(n,n+2,k,k,h,18,False,1)
    stats,f=verifier.prove(b,maxboxes=4000)
    print(b,stats['boxes'],f,flush=True)
