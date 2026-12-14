"""Sequential exact boards with a capped box count. Preserve each completed case."""
from pathlib import Path
import sys,argparse
sys.setrecursionlimit(4000)
sys.path.insert(0,str(Path(__file__).resolve().parent))
from portside7 import *
from time import perf_counter
if not __debug__:raise RuntimeError('Assertions required')
if __name__=='__main__':
    a,b,k,limit,*items=[int(x) for x in sys.argv if x.isdigit()]
    assert 60<=a<=b<=79 and 7<=k<=8 and '--simple' in sys.argv and limit>0
    if not items:items=[10*h+br for h in range(k,11)for br in range(1,4)]
    assert len(set(items))==len(items)
    failed=0;total=0;start=perf_counter()
    for n in range(a,b+1):
        for x in items:
            h,j=divmod(x,10)
            assert k<=h<=10 and j in (1,2,3)
            B=march.Slender(n,n,k,k,h,h,False,min(j,2),j==3)
            stats,exc=verifier.prove(B,maxboxes=limit)
            total+=stats['boxes']
            if exc is None:print('PASS',n,n,k,h,h,j,stats['boxes'],round(perf_counter()-start,3),dict(stats),flush=True)
            else:
                failed+=1
                print('FAIL',B,stats['boxes'],exc,flush=True)
    print('Sweep',a,b,k,10,(b-a+1)*len(items)-failed,(b-a+1)*len(items),failed,total,round(perf_counter()-start,2),flush=True)
    if failed:raise SystemExit(2)
