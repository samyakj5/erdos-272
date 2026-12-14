"""Trial certificates. --boost selects checked C++ twins; omit for plain Python."""
import sys
from sweep import *
from field import Slender,survey
from sixty import sixty
import center,economy,private,sharp
if '--boost' in sys.argv:
    import reactor
    reactor.install()
    center.seat_slots=reactor.seats
else:
    S.eligible=lru_cache(290000)(S.eligible)
    # Explicitly select only the sharp.py per-step and economy.py refinements.
    from lower import Geometry
    def direct(X,s):
        if not s:return 0
        B=X.B
        assert B.lower()>=3*s+2
        return sum(sharp.more(X,s,d) for d in range(1,(B.M-1)//(B.lower()-s-1)+1))
    economy.preSeat=direct
    Geometry.near=economy.economical
def launch(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    if early is not None:
        early=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//12))//4)
    best=sixty(B,G,limit,level,refined,dbg,early)
    L=B.lower()
    if not level or not 7<=L<=13 or (early is not None and best[0]<=early) or '--simple' in sys.argv:return best
    X=Geometry(B,G,2)
    near=[X.near(i)for i in range(1,(L-2)//3+1)]
    i,j,k=(near+[0]*3)[:3]
    for u,opts in front(B.M,L,B.K,B.V,G.hi):
        y=shape(B,G,u)
        got=min((a+b*y+d*i+e*j+f*k)//v for a,b,d,e,f,v in opts)
        best=min(best,(got,u,'skipend'))
        if early is not None and best[0]<=early:break
    return best
verifier.estimate=launch
def run():
    args=[int(x)for x in sys.argv if x.isdigit()]
    if '--fine' in sys.argv:survey(*args)
    else:trial(*args)
if __name__=='__main__':run()
