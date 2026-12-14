import sys
from pathlib import Path
low=Path(__file__).resolve().parents[5]/'side42b'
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
sys.path.insert(0,str(Path(__file__).resolve().parents[3]))
import lockother
sys.path.pop(0)
def mason(B,G,goal,debug=False):
 n=B.N;h=B.H;o=G.lo
 if n>60 or h<=4 or o!=G.hi or o>18 or G.ha-G.la>12 or G.hz-G.lz>95 or G.he-G.le>95:return None
 if o==n or n-o+1<=G.ha:return None
 w=n-o+1;sl=G.la+((w-G.la)%2)
 q=-1
 for d in range(sl,G.ha+1,2):
    a=(w-d)//2
    cap=n*(n-1)//2+(n+3)//4-a*(w-a)+G.lz+G.le
    v=lockother.quick(n,o,a,G.hz,G.he,h,3 if B.pair else B.branch,0,cap,debug)
    if v>cap:return None
    q=goal
 return max(0,q)
def mgates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
 goal=(B.budget4()+G.minimum(B.N))//4
 if level and G.lo==G.hi and G.hi<=2 and G.hz-G.lz<=2 and G.ha-G.la<=3:
    v=mason(B,G,goal,dbg)
    if v!=None:return v,0,'mason'
 a=entry.gates(B,G,limit,level,refined,dbg,early)
 if level and a[0]>goal and G.ha-G.la<=3 and G.hz-G.lz<=12 and G.he-G.le<=15 and (G.hi<=5 or G.hz==G.lz and G.he==G.le):
    v=mason(B,G,goal,dbg)
    if v!=None:return v,0,'mason'
 return a
def run(n,k,p,estimate=mgates):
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



