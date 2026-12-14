"""Iris verification for families with minimum size below five."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from iris import *
def check(n,p,like=0):
 assert 22<=n<=30 and 0<=2*p<n and like in (0,2,3,4)
 setup(n)
 start=monotonic()
 good=[0]*6;bad=cnt=0
 for m in ([like] if like else (2,3,4)):
    for X in combinations(range(n),m):
       if X[0]>p or X[-1]<p:continue
       W=sum(1<<i for i in X)
       cnt+=1;issues=[]
       for j,(t,level) in enumerate(((4,0),(3,0),(3,1),(4,1))):
          done,res=trial(n,p,W,t,W,m=m,level=level)
          if done:
             good[j]+=1;break
          issues.append(res[:6])
       else:
          bad+=1
          print('hold',n,p,W,issues,flush=True)
       if cnt%1000==0:print('step',n,p,cnt,good,bad,round(monotonic()-start,2),flush=True)
 print('FAIL'if bad else 'PASS',n,p,like,cnt,good,bad,round(monotonic()-start,2),flush=True)
 return bad
if __name__=='__main__':
 if not __debug__:raise RuntimeError('requires assertions')
 assert len(sys.argv)in (3,4)
 assert not check(*map(int,sys.argv[1:]))
