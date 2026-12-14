import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libgust489.so'))
def get(f):return (f,lib)
I=ct.c_int
_gust=ct.CFUNCTYPE(I,*([I]*8+[P]))(get("gust6"))
keys=(51,52,53,54,62,63,64,41,42,43)
def scores(n,p,a,t,z,e,q,deep=0,skip=0):
    assert 35<=n<=53 and 0<=p<n and 1<=a<=p+1 and 1<=t<=n-p and min(z,e,q,skip)>=0
    out=(I*13)(*([skip]*10))
    if _gust(n,p,a,t,z,e,q,deep,out)!=1:raise ArithmeticError("gust")
    return tuple(out[10:]),dict(zip(keys,out))
def beta(*args,**kw):
    return scores(*args,**kw)[1]
go=ct.CFUNCTYPE(I,*([I]*8+[P,P,I]))(get('cumin53'))
@lru_cache(None)
def tax(n):
    extra={6:3,10:1,12:5,18:1,30:1}
    return (I*n)(*(extra.get(g,0) for g in range(n)))
def info(n,p,a,t,z,e,q,rounds):
    assert 35<=n<=53 and 0<=p<n and 0<=a<=p+1 and 0<=t<=n-p and (a==0)==(t==0) and min(z,e,q)>=0
    costs=(I*16)()
    if go(n,6,p,a,t,z,e,q,tax(n),costs,rounds)!=1:raise ArithmeticError("gust info")
    return tuple(costs[:15])
recolor=ct.CFUNCTYPE(I,I)(get('remix'))
