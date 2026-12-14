"""Replay individual low-board cases with the rooted-rate and overlap refinement."""
import sys
if not __debug__:raise RuntimeError
from silverbell import *
from time import perf_counter
if __name__=='__main__':
    n,k,*items=[int(x) for x in sys.argv if x.isdigit()]
    assert 80<=n<=149 and 7<=k<=8 and '--simple' in sys.argv
    if not items:items=[10*h+br for h in range(k,11)for br in range(1,4)]
    failed=0;start=perf_counter()
    for x in items:
        h,j=divmod(x,10)
        assert k<=h<=10 and j in (1,2,3)
        B=march.Slender(n,n,k,k,h,h,False,min(j,2),j==3)
        stats,exc=verifier.prove(B,maxboxes=120000)
        if exc is None:print('PASS',n,n,k,h,h,j,stats['boxes'],round(perf_counter()-start,3),dict(stats),flush=True)
        else:
            failed+=1
            print('FAIL',B,stats['boxes'],exc,flush=True)
    print('Sweep',n,n,k,10,len(items)-failed,len(items),failed,round(perf_counter()-start,2),flush=True)
    if failed:raise SystemExit(2)
