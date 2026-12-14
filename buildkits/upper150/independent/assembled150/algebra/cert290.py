"""Check every remaining case on 290–299, assuming low_joint.md and the thresholds in hull.md."""
import hull as hull_module, joint290
from hull import joint,hull,trial,verifier
from detailed import star as plain_star
from structured import structured,star as charged
import sys

def plan():
    for n in range(290,300,2):
        if n>=294:
            yield n,n+1,7,14,joint
        else:
            yield n,n+1,7,10,joint
            yield n,n+1,11,12,hull
            yield n,n+1,13,13,joint
            yield n,n+1,14,14,structured

def check(selected=()):
    if not __debug__:raise RuntimeError('Assertions required')
    seen=set()
    total=0
    for N,M,l,u,estimate in plan():
        key=(N,M,l,u)
        if selected and selected!=key:continue
        for n in range(N,M+1):
            for k in range(l,u+1):
                assert (n,k) not in seen
                seen.add((n,k))
        joint290.star=hull_module.star=charged if estimate is structured else plain_star
        verifier.estimate=estimate
        count,fail=trial(N,M,l,u,15,550000)
        assert not fail,fail
        total+=count
    if selected:assert seen
    else:assert seen=={(n,k) for n in range(290,300) for k in range(7,15)}
    print('Verified',selected if selected else '290–299',total,flush=True)
if __name__=='__main__':
    check(tuple(int(x) for x in sys.argv if x!='--side' and x!=sys.argv[0]))
