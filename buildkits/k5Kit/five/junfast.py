"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libjunfast.so'))
def get(f):return (f,lib)
I=ct.c_int


from time import monotonic
f=ct.CFUNCTYPE(I,*([I]*12+[P]))(get('junfast'))
def solve(n,p,a,t,z,e,q,goal,k=5,rounds=2,mod=6,limit=500):
 assert 1<=a<=p+1 and 1<=t<=n-p and n<=53 and k in (5,6) and 0<=rounds<=18 and min(z,e,q)>=0 and 0<mod<=120 and goal>0
 info=(I*128)();v=f(n,p,a,t,z,e,q,rounds,goal,mod,limit,k,info)
 return v,tuple(info[:mod+3])

if __name__=='__main__':
 for key in sys.argv[1:]:
    u,p,a,t,s,z,k,*rest=map(int,key.split(':'))
    q=a*t-s;goal=u*(u-1)//2+(u+3)//4-s
    start=monotonic()
    v,d=solve(u,p,a,t,z,q-z,q,goal,k,*rest)
    print('YES' if v<=goal else 'NO',u,p,a,t,s,z,q,v,goal,d,round(monotonic()-start,4),flush=True)

