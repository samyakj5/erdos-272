"""Optional compiled implementation of the regular grid slot DP."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libfir.so'))
def get(f):return (f,lib)
I=ct.c_int


from time import monotonic
f=ct.CFUNCTYPE(I,*([I]*11+[P]))(get('fir'))
def solve(n,p,a,t,z,e,q,goal,rounds=4,mod=6,limit=2000):
 assert 1<=a<=p+1 and 1<=t<=n-p and n<=49 and 0<=rounds<=18 and min(z,e,q)>=0 and 0<mod<=120 and goal>0
 info=(I*128)();v=f(n,p,a,t,z,e,q,rounds,goal,mod,limit,info)
 return v,tuple(info[:mod+3])
if __name__=='__main__':
 for line in sys.stdin:
    if not line.startswith('miss '):continue
    import ast
    u,h,p,a,A,t,T,s,q,Z,z,nxt=map(int,line.split()[1:13])
    assert a==A and t==T
    x=ast.literal_eval(line.split('(',1)[1].split(')',1)[0])
    goal=2*(u*(u-1)//2+(u+3)//4-s)+1-x[11]
    start=monotonic();v,d=solve(u,p,a,t,z,q-Z,q,goal,4,6,2000)
    print('YES' if v<=goal else 'NO',u,h,p,a,t,s,z,q,v,goal,d,round(monotonic()-start,3),flush=True)

