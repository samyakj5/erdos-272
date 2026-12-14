"""No-partial only through 25. General first branch thereafter, positive ordinary count, one endpoint geometry or a family of them."""
import sys,time
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from wing401 import trial
from functools import lru_cache
from collections import Counter
@lru_cache(None)
def geometry(n,p):
 reg5=reg=0
 for d in range(2,(n-1)//3+1):
  t4=[0]*d;t5=[0]*d
  for x in range(p+1):
   t4[x%d]+=p<=x+3*d<n
   h=max(p+(x-p)%d,x+4*d)
   if h<n:t5[x%d]+=1+(n-1-h)//d
  reg5+=max(t5);reg+=max(r+a for a,r in zip(t4,t5))
 target=n*(n-1)//2+(n+3)//4
 return target-(12*n-64+reg)
@lru_cache(None)
def short(A,T):
 return sum(min(T,2-i)for i in range(min(2,A)))
def solve(n,A,T,L,amin=None,tmin=None,loose=0,limit=0,dbg=False):
 st=time.monotonic();stats=Counter()
 assert 23<=n<=29 and 1<=A<=T and __debug__
 amin=A if amin is None else amin;tmin=T if tmin is None else tmin
 initial=(A*T-short(A,T)-1,A*T-1)
 floor=max(0,geometry(n,L+A-1),loose)
 todo=[(short(A,T),A*T-1-floor,0,A*T-amin-tmin+1)]
 while todo:
  l,h,lo,hi=todo.pop()
  if limit and stats['native']>=limit:return False,stats,(l,h,lo,hi,'timeout')
  lo=max(0,lo)
  # Short arm prefixes are absent and covered.
  shortmin=min(2,amin)+min(2,tmin)-1
  l=max(l,lo+shortmin)
  hi=min(hi,h-shortmin)
  if l>h or lo>hi:continue
  e=h-lo
  stats['native']+=1
  g=trial(n,A,T,hi,e,L,l,3 if n<=25 else 0,dbg,amin,tmin,h)
  if g==1:
   stats['pass']+=1;continue
  stats['miss'+str(g)]+=1
  if l==h and lo==hi:return False,stats,(l,h,lo,hi,g)
  if (h-l)*3>=hi-lo:
   mid=(h+l)//2
   todo.extend([(mid+1,h,lo,hi),(l,mid,lo,hi)])
  else:
   mid=(hi+lo)//2
   todo.extend([(l,h,mid+1,hi),(l,h,lo,mid)])
  if stats['native']%40==0:print('progress',n,A,T,L,amin,tmin,stats['native'],len(todo),round(time.monotonic()-st,2),flush=True)
 return True,stats,()
def job(n,o,A,L,loose=0,limit=0,dbg=0):
 T=n+1-o-A
 now=time.monotonic()
 ok,stats,g=solve(n,A,T,L,loose=loose,limit=limit,dbg=bool(dbg))
 print('done',n,o,A,L,'PASS'if ok else 'FAIL',dict(stats),g,round(time.monotonic()-now,3),flush=True)
 return ok
if __name__=='__main__':
 job(*map(int,sys.argv[1:]))
