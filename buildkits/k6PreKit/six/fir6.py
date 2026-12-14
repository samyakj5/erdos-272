"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libfir6.so'))
def get(f):return (f,lib)
I=ct.c_int


from time import monotonic
f=ct.CFUNCTYPE(I,*([I]*11+[P]))(get('fir6'))
def solve(n,p,a,t,z,e,q,goal,rounds=4,mod=6,limit=2000):
 assert 0<=a<=p+1 and 0<=t<=n-p and (a==0)==(t==0) and n<=53 and 0<=rounds<=18 and min(z,e,q)>=0 and 0<mod<=120 and goal>0
 info=(I*128)();v=f(n,p,a,t,z,e,q,rounds,goal,mod,limit,info)
 return v,tuple(info[:mod+3])

