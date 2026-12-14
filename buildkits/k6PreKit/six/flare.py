"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libflare.so'))
def get(f):return (f,lib)
I=ct.c_int


run=ct.CFUNCTYPE(I,*(I,)*12,P)(get('flare'))
def spectrum(n,p,a,t,z,e,q,goal,depth):
    assert __debug__ and 31<=n<=53 and 1<=a<=p+1 and 1<=t<=n-p and 0<=n+1-a-t<=12 and 0<=q<800 and min(z,e)>=0 and goal>=0 and depth%10 in (2,3,4,5)
    zdata=(I*816)()
    val=run(n,p,p+1-a,p+t-1,z,e,q,6,6,6,depth,goal,zdata)
    if val>goal:return (),zdata[:12]
    prices=[(zdata[2]+u)//6 for u in zdata[16:17+q]]
    assert all(prices[i]<=prices[i+1] for i in range(q)) and prices[-1]<=val
    return prices,zdata[:12]
