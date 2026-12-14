import sys
from tide28 import *
import cloud44
previous=gates
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 val=previous(B,G,limit,level,refined,dbg,early)
 goal=(B.budget4()+G.minimum(B.N))//4
 if not level or val[0]<=goal:return val
 X=Geometry(B,G,level)
 if G.hi!=G.lo or G.hz-G.lz>18 or G.he-G.le>18:return val
 p=cloud44.cross(B.N,B.lower(),G.hi,G.hz,G.he,min(X.A,X.T))
 if dbg:print('cloud',B,G,p,goal)
 return min(val,(p,0,'cloud'))
step16.gates=gates

import apex9
if not __debug__:raise RuntimeError
def sweep(n,k,pairs):
    import time
    start=time.monotonic()
    assert 60<=n<=119 and k in (4,5,6,9)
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







