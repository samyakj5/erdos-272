"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libarnica.so'))
def get(f):return (f,lib)
I=ct.c_int

from time import monotonic
from math import comb
U=ct.c_uint64
sys.path.insert(0,str(here))
from tax5 import partial
f=ct.CFUNCTYPE(I,*([I]*7+[P]))(get("arnica"))
def solve(n,p,l=5,limit=5000,aim=None,mod=6,off=0):
 t=monotonic()
 if aim is None:aim=2*(comb(n,2)+(n+3)//4)+1-partial(n)
 info=(I*90)()
 a=f(n,p,aim,l,limit,mod,off,info)
 print(n,p,aim,a,"PASS" if a<=aim else"OPEN",(off,tuple(info[:8]),sum(info[4:])),round(monotonic()-t,2),flush=True)
 return a
if __name__=='__main__':
 for n in map(int,sys.argv[1:]):
    for i in range(6):solve(n,n//2,limit=5000,off=i)

def ceiling(n,p,goal,rounds=6,limit=7000,mod=6):
 """Upper bound for W+2R, W=K5 one-label, R=nonordinary regular, size>=5, hull pivot p."""
 assert 22<=n<=49 and 0<=p<n and 0<=rounds<=80 and 0<limit<10**9 and 1<=mod<=120 and 1<=goal<10**6
 high=0
 for off in range(mod):
    out=(I*90)()
    v=f(n,p,goal,rounds,limit,mod,off,out)
    if v>goal and mod==6:
       top=0
       for j in (off,off+6):
          top=max(top,f(n,p,goal,rounds+3,limit,12,j,out))
       v=min(v,top)
    high=max(high,v)
 return high
