from mixed import *
if '--side' in sys.argv:
    from accel_sharp import *
else:
    from sharp import *
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'pairs'))
from strong_box import cap as strong_box_cap
@lru_cache(20000)
def s_cap(N,M,k,G):
    b=Improved(N,M,k,k,k,k)
    return strong_box_cap(N,M,k,G,Geometry(b,G,2).near(1))
def counts(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    bound=mixed(B,G,limit,level,refined,dbg,early)
    if early is not None and bound[0]<=early:return bound
    if B.K>=15 and level>0:
        q=s_cap(B.N,B.M,15,G)
        bound=min(bound,((q+B.budget4())//4+1,0,'triple'))
    return bound
verifier.estimate=counts
def detailed(N,M,kmax=15,kmin=2,maximum=500000,full=False):
    assert 300<=N<=M<=329 and kmax<=15
    old=verifier.prove
    def patched(B,**kwargs):
        if isinstance(B,Twin) and B.branch==1 and B.K in (9,10,11):
            bands=[replace(B,V=B.K+2),replace(B,H=B.K+3)]
        elif isinstance(B,Twin) and B.branch==2 and B.K==9:
            bands=[replace(B,V=14),replace(B,H=15)]
        elif B.K==5 and not B.through:
            bands=[replace(B,V=10),Improved(N,M,5,5,11,B.V,True)]
        else:bands=[B]
        stats=Counter()
        for b in bands:
            s,f=old(b,**kwargs)
            stats+=s
            if full or f: print(b,s['boxes'],f,flush=True)
            if f:return stats,f
        return stats,None
    verifier.prove=patched
    try:return verify(N,M,kmax,18,kmin,maximum)
    finally:verifier.prove=old

if __name__=='__main__':
    args=list(map(int,[x for x in sys.argv if x.isdigit()]))
    detailed(*args,full='--full' in sys.argv)
