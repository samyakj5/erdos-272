"""Verify boards 280–283 with the complementary thresholds of clusters.md."""
from clusters import focused,clusters,trial,verifier
import sys

def plan():
    yield 280,281,6,13,focused
    yield 280,281,14,14,clusters
    yield 282,283,6,14,focused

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
        verifier.estimate=estimate
        count,fail=trial(N,M,l,u,15,350000)
        assert not fail,fail
        total+=count
    if selected:assert seen
    else:assert seen=={(n,k) for n in range(280,284) for k in range(6,15)}
    print('Verified',selected if selected else '280–283',total,flush=True)
if __name__=='__main__':
    check(tuple(int(x) for x in sys.argv[1:] if x!='--side'))
