import sys,time,math
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libap407.so'))
def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,*(I,)*8,P)(get('test407'))
def verify(n,p,q,L,cap=21,level=0,rounds=64,cut=6):
  n=int(n);r=(I*32)()
  target=q*(n*(n-1)//2+(n+3)//4+1)
  U=(21*(n-4)-74) if L else 0
  W=math.comb(n,3)-(n-1)**2//4
  b=target-(W+(q-cut)*min(n,cap)+L*U)
  v=run(n,p,q,L,rounds,b-1 if level else 0,level,cut,r)
  assert v==1
  R,G,m,S,E,H,Y,A,B,C,D,F,M,J=map(int,r[:14])
  print('test',n,p,q,L,cap,'cut',cut,'short',r[26],'grid',R,'rew',E,'groups',G,'ct',m,'sum',S,'target',b,'joint',J,'slack',b-J,'stats',list(r[14:22]),flush=True)
  return b-J
if __name__=='__main__':
 for arg in sys.argv[1:]:
  n=int(arg)
  for cut in (4,5,6,7,8):
   t=time.monotonic();verify(n,(n-1)//2,14,0,n,cut=cut)
   print('time',round(time.monotonic()-t,3),flush=True)
