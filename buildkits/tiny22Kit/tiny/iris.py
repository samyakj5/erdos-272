"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libiris.so'))
def get(f):return (f,lib)
I=ct.c_int

from time import monotonic
from math import comb
U=ct.c_uint64
from math import comb
from itertools import combinations
sys.path.insert(0,str(here))
from forms import terms
prep=ct.CFUNCTYPE(I,I,I,P)(get('input'))
invoke=ct.CFUNCTYPE(I,I,I,U,I,U,U,U,I,I,P)(get('irischeck'))
def setup(n):
 E=terms(n)
 nr=prep(n,len(E),(U*len(E))(*E));assert nr>0
 print('input',n,len(E),nr,flush=True)
def trial(n,p,hubs,t,X=0,Y=0,pair=0,m=4,level=0):
 out=(I*20)()
 z=invoke(n,p,hubs,t,X,Y,pair,m,level,out)
 assert z>=0
 return z,tuple(out[:8])
