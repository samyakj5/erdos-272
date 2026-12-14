"""Requires k=h=4 and global hull pivot. Second result includes excess over n−1 short reserve."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libtrace422.so'))
def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,*(I,)*9,P)(get('trace422'))
def trial(n,p,l,r,z,e,q,s=6,target=1500):
    d=(I*4)()
    ans=run(n,p,l,r,z,e,q,s,target,d)
    return ans,*d[:2]
