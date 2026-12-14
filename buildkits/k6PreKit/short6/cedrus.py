"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libcedrus.so'))
def get(f):return (f,lib)
I=ct.c_int


from math import comb
from time import monotonic
go=ct.CFUNCTYPE(I,*([I]*8+[P,I,I]))(get('clique'))
tab=[0,0,0,0,0,0,0,0,0,1,2,3,4,4,4,4,5,6]
def fee(n):
 return sum(tab[min((n-1)//g+1,len(tab)-1)] for g in range(1,n))
def test(n,p,stride,offset,short=0,order=3,limit=2500,q=15):
 g=q*(comb(n,2)+(n+3)//4+1)-comb(n,3)+(n-1)**2//4-(fee(n) if q==15 else 0)-short
 t0=monotonic()
 out=(I*100)()
 t=go(n,6,p,q,g,order,50,limit,out,stride,offset)
 assert t in (0,1), (t,n,p)
 print('PASS' if t else'OPEN',n,p,short,g,order,list(out[:5]),list(out[5:10]),list(out[37:42]),list(out[72:90]),list(out[90:94]),round(monotonic()-t0,3),flush=True)
if __name__=='__main__':
 for arg in sys.argv[1:]:
    items=list(map(int,arg.split(':')))
    test(*items[:4],limit=items[4])

