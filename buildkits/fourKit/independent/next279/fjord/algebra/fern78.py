import sys
from pathlib import Path
low=Path(__file__).resolve().parents[4]/'agents'/'algebra'/'check42'
import importlib.abc,importlib.util
class Select(importlib.abc.MetaPathFinder):
 def find_spec(self,name,path,target=None):
    if name in ('accel_sharp','accel_corr','reactor','atlas','flank'):
        return importlib.util.spec_from_file_location(name,low/(name+'.py'))
sys.meta_path.insert(0,Select())
from fern76 import *
import sys,time,flank
import fern76 as entry
import fern70 as f
import portside6
if "--fastjoint" in sys.argv:
 import fastjoint
 fastjoint.install()
tm.native=portside6.native
def steps42(B,G,L,allow):
    n=B.N;k=B.K;V=B.V
    assert n==B.M and 42<=n<=69 and 1<=len(allow)<=4
    X=Geometry(B,G)
    R=max(0,min(X.A,X.T)-X.mid)
    lo,T=flank.base(n,k,V,L,tuple(allow))
    return [0,0]+[flank.bound(n,k,V,L,d,G.hi,G.hz,R,lo,T) for d in range(2,(n-1)//(L-1)+1)]
for row in (entry.ag/'structure'/'tab4259.log').read_text().splitlines():
 n,t,h,*arr=map(int,row.split())
 assert 42<=n<=59 and len(arr)==11 and arr[0]==0 and (n,t,h) not in fare()
 fare()[n,t,h]=arr
flank.stepcosts=steps42
def run(n,k,p,estimate=entry.gates):
 assert 42<=n<=69 and k==4 and p and all(5<=x//10<=10 for x in p)
 step16.gates=estimate
 start=time.monotonic()
 bad=0;count=0
 for x in p:
     h,j=divmod(x,10)
     assert k<=h<=11 and 1<=j<=3
     B=march.Slender(n,n,k,k,h,h,False,min(2,j),j==3)
     verifier.estimate=estimate if k<=6 else apex9.bridge if j==1 else apex9.prism.check
     s,f=verifier.prove(B,maxboxes=180000)
     if f is None:print('PASS',n,n,k,h,h,j,s['boxes'],round(time.monotonic()-start,3),dict(s),flush=True)
     else:
         bad+=1
         print('FAIL',n,k,h,j,s['boxes'],f,flush=True)
     count+=1
 print('Sweep',n,n,k,10,count-bad,count,bad,round(time.monotonic()-start,3),flush=True)
if __name__=='__main__':
 n,k,*p=[int(v)for v in sys.argv if v.isdigit()]
 run(n,k,p)

