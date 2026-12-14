"""Requires k=h=4 and global hull pivot. Second result includes excess over n−1 short reserve."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libouter426.so'))
def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,*(I,)*12,P)(get('outer426'))
def trial(n,p,l,r,z,e,q,s=6,m=0,j=0,depth=2,target=1500):
    if not m:m=s
    if not j:j=s
    assert __debug__ and 25<=n<=49 and 0<=l<=p<=r<n and min(z,e,q)>=0 and s in (5,6) and 3<=m<=s and 1<=j<=s and 2<=depth<=3
    O=[i for i in range(n)if i<l or i>r];assert len(O)<=12
    fees={6:4,10:1,12:4,18:1,24:1,30:1}
    base=sum(n-s+2+fees.get(y-x,0) for i,y in enumerate(O)for x in O[:i])
    base//=depth*(depth-1)//2
    maxcolor=2*target+1-base
    if maxcolor<0:return target+1,base,0,0
    d=(I*4)()
    value=run(n,p,l,r,z,e,q,s,m,j,depth,maxcolor,d)
    return (base+value)//2,base,*d[:2]
if __name__=='__main__':
 from time import monotonic
 for n,p,a,t,z,q in [(37,18,17,16,1,17),(37,18,17,16,31,47),(41,20,20,17,22,42),(45,22,20,19,35,59),(49,24,25,20,32,47)]:
  B=n*(n-1)//2+(n+3)//4;goal=B-a*t+q
  for s in (5,6):
   for k in [2,3]:
    t0=monotonic();v=trial(n,p,p-a+1,p+t-1,z,q-z,q,s=s,depth=k,target=goal-(n if s==6 else 0))
    print(n,p,a,t,z,q,s,k,v,'slack',goal-v[0]-(n if s==6 else 0),'time',round(monotonic()-t0,3),flush=True)
