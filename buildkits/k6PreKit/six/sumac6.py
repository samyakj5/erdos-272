"""Bounds W+2R for measured size at least 6. Same geometry as Poplar6."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libsumac6.so'))
def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,*(I,)*15,P)(get('sumac6'))
def spectrum(n,p,a,t,z,e,q,target,z0=0,mod=6,depth=6,limit=40,reps=1,jump=0,order=3):
    assert __debug__ and 31<=n<=53 and 0<=p<n and 1<=a<=p+1 and 1<=t<=n-p
    assert 0<=z0<=z and min(z,e,q)>=0 and max(z,e,q)<=729 and 1<=mod<=256 and 0<=depth<=35
    d=(I*810)()
    value=run(n,p,a,t,z0,z,e,q,target,mod,depth,limit,reps,jump,order,d)
    if value<0:raise OverflowError('too many candidates')
    return d[8:q+9],d[:7]
