import sys
from archHigh import *
import apex9
if not __debug__:raise RuntimeError
def sweep(n,k,pairs):
    import time
    start=time.monotonic()
    assert 80<=n<=119 and k in (4,5,6,9)
    bad=0;count=0
    for x in pairs:
        h,j=divmod(x,10)
        assert k<=h<=14 and 1<=j<=3
        B=march.Slender(n,n,k,k,h,h,False,min(2,j),j==3)
        verifier.estimate=gates if k<=6 else apex9.bridge if j==1 else apex9.prism.check
        s,f=verifier.prove(B,maxboxes=60000)
        if f is None:print('PASS',n,n,k,h,h,j,s['boxes'],round(time.monotonic()-start,3),dict(s),flush=True)
        else:
            bad+=1
            print('FAIL',n,k,h,j,s['boxes'],f,flush=True)
        count+=1
    print('Sweep',n,n,k,10,count-bad,count,bad,round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':
 n,k,*p=[int(v)for v in sys.argv if v.isdigit()]
 sweep(n,k,p or [10*h+j for h in range(k if k<9 else 10,11)for j in [1,2,3]])

