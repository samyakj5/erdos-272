"""Verify boards 284–289 with the complementary thresholds of focused.md."""
import hull as hull_module, joint290
from hull import hull,trial,verifier
from detailed import star as plain_star
from focused import focused,star as charged
import sys

def plan():
    for n in range(284,290,2):
        yield n,n+1,7,13,hull
        yield n,n+1,14,14,focused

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
        joint290.star=hull_module.star=charged if estimate is focused else plain_star
        verifier.estimate=estimate
        count,fail=trial(N,M,l,u,15,350000)
        assert not fail,fail
        total+=count
    if selected:assert seen
    else:assert seen=={(n,k) for n in range(284,290) for k in range(7,15)}
    print('Verified',selected if selected else '284–289',total,flush=True)
if __name__=='__main__':
    check(tuple(int(x) for x in sys.argv[1:] if x!='--side'))
