"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libbasil.so'))
def get(f):return (f,lib)
I=ct.c_int

from time import monotonic
from math import comb
U=ct.c_uint64
sys.path.insert(0,str(here))
from tax5 import partial
f=ct.CFUNCTYPE(I,*([I]*8+[P]))(get("basil"))
def solve(n,p,a,t,z,e,q,rounds=4):
 assert a<=p+1 and t<=n-p and n<=49 and 0<=rounds<=18 and min(a,t,z,e,q)>=0
 info=(I*24)();v=f(n,p,a,t,z,e,q,rounds,info)
 return v,tuple(info[:rounds+4])
if __name__=='__main__':
 for line in sys.stdin:
    if not line.startswith("miss "):continue
    u,h,p,a,A,t,T,s,q,Z,z,nxt=map(int,line.split()[1:13])
    assert a==A and t==T
    start=monotonic();v,d=solve(u,p,a,t,z,q-Z,q)
    print(u,h,p,a,t,s,z,q,v,d,round(monotonic()-start,2),flush=True)
