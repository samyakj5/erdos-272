"""Tighten the final short-member allowance after the initial Iris pass."""
from pathlib import Path
import sys,ast
from math import gcd,comb
from itertools import combinations
def points(x):
 return tuple(y for y in range(x.bit_length())if x>>y&1)
def ap(x):
 t=points(x)
 return len(t)>0 and (len(t)<3 or len(set(v-u for u,v in zip(t,t[1:])))==1)
def debt(x,y,t):
 amount=42
 for i,j,k in combinations(points(y),3):
    g=gcd(j-i,k-i)
    if not all(y>>a&1 for a in range(i,k+1,g)):
       amount-=3+t*sum(x>>a&1 for a in (i,j,k))
 return max(0,amount)
def cap(still,x,pair,t):
 zero=0;best={}
 for y in still:
   if y&pair!=pair or x!=y and not ap(x&y):continue
   w=debt(x,y,t)
   marks=tuple(i for i in points(y&~pair)if not ap(pair|1<<i))
   if not marks:zero+=w
   else:
      for i in marks:best[i]=max(best.get(i,0),2*w//len(marks))
 return zero+sum(best.values())//2
def close(path):
 failures={};seen=0
 for line in Path(path).read_text().splitlines():
   if line.startswith('hold '):
      _,n,p,x,r=line.split(' ',4)
      x=int(x)
      assert x.bit_count()==4 and x not in failures and not seen
      issues=ast.literal_eval(r)
      assert len(issues)==4
      failures[x]=int(n),int(p),issues
   elif line.startswith(('PASS ','FAIL ')):
      assert not seen
      seen=1
      _,n,p,like,count=line.split(' ',5)[:5]
      n,p,like,count=map(int,(n,p,like,count))
      want=sum(comb(n,m)-comb(p,m)-comb(n-p-1,m)for m in (2,3,4))
      assert like==0 and count==want and int(line.split()[-2])==len(failures)
 assert seen
 for x,(a,b,_)in failures.items():
    assert (a,b)==(n,p) and x.bit_length()<=n
 still=dict(failures);rounds=0
 while still:
    remove=[]
    for x,(_,_,issues) in still.items():
       possible=False
       for c,d in combinations(points(x),2):
          pair=(1<<c)|(1<<d)
          for t,(b,s,l,g,e,v)in zip((4,3,3,4),issues):
             if v>0 and l>0 and v+cap(still,x,pair,t)<b:break
          else:
             possible=True;break
       if not possible:remove.append(x)
    if not remove:break
    for x in remove:del still[x]
    rounds+=1
 print('FAIL'if still else'PASS',n,p,'SHORT',count,len(failures),rounds,len(still),list(still)[:12],flush=True)
 return len(still)
if __name__=='__main__':
 if not __debug__:raise RuntimeError('requires assertions')
 assert len(sys.argv)>1
 assert sum(close(p)for p in sys.argv[1:])==0
