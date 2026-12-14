"""No partial two- or three-point intersection at minimum five."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libsoft425.so'))
def get(f):return (f,lib)
I=ct.c_int

run=ct.CFUNCTYPE(I,*(I,)*8,P,P)(get('soft425'))
def fee(n):
 x=[0]*n
 for k,w in [(6,4),(10,2),(12,5),(18,2),(24,1),(30,1)]:x[k]=w
 return tuple(x)
@lru_cache(None)
def tax(n):return (I*n)(*fee(n))
def trial(n,h,p,a,t,z,e,q):
 assert __debug__ and 50<=n<=59 and 5<=h<=8 and 0<=p<n and 0<=a<=p+1 and 0<=t<=n-p and (a==0)==(t==0) and min(z,e,q)>=0
 d=(I*16)(); value=run(n,h,p,a,t,z,e,q,tax(n),d)
 return value,tuple(d[:7])
def short(a,t):return sum(max(0,min(t,5-i))for i in range(min(5,a)))
def axis(a,t):return min(a,5)+min(t,5)-1

def zlimit(a,A,t,T,q):
    hi=min((A-1)*(T-1),q-axis(a,t))
    if hi<=0:return hi
    while True:
       core=sum((a-i)*(t-j)>hi or not i or not j for i in range(min(5,a))for j in range(min(5-i,t)))
       other=q-core
       if other>=hi:return hi
       hi=other
def cover(n,h,p,dbg=False,limit=30000):
 from collections import Counter
 from time import monotonic
 start=monotonic()
 stat=Counter();B=n*(n-1)//2+(n+3)//4
 R,X=trial(n,h,p,0,0,0,0,0)
 print('base',n,h,p,R,B,B-R,X,flush=True)
 if R>B:return False
 # Required number s of actual ordinary members with length at least six.
 stack=[(1,p+1,1,n-p,B-R+1,0,n*n)]
 while stack:
    a,A,t,T,s,zlo,zhi=stack.pop()
    while True:
       m=s+short(a,t);b=max(a,(m+T-1)//T);u=max(t,(m+A-1)//A)
       if b==a and u==t:break
       a,t=b,u
       if a>A or t>T:break
    if a>A or t>T:continue
    q=A*T-s;z=min(zhi,zlimit(a,A,t,T,q));e=q-zlo
    if z<zlo:continue
    if 4*a*t>=A*T*3 or (A-a)+(T-t)<=3:
       stat['trials']+=1
       R,X=trial(n,h,p,a,t,z,e,q)
       nxt=B-R+1
       if dbg or stat['trials']%100==0:print('trial',n,h,p,a,A,t,T,s,q,zlo,z,nxt,X,dict(stat),round(monotonic()-start,2),flush=True)
       if nxt>A*T-short(A,T):stat['cert']+=1;continue
       if nxt>s:
          stack.append((a,A,t,T,nxt,zlo,z))
          stat['step']+=1
          continue
    stat['split']+=1
    if a==A and t==T:
       if z<=zlo or stat['trials']>=limit:
          print('miss',n,h,p,a,A,t,T,s,q,zlo,z,nxt,X,dict(stat),round(monotonic()-start,2),flush=True)
          return False
       mid=(z+zlo)//2
       stack.append((a,A,t,T,s,zlo,mid))
       stack.append((a,A,t,T,s,mid+1,z))
    elif (A-a)*T>=(T-t)*A:
       mid=(A+a)//2
       stack.append((a,mid,t,T,s,zlo,z))
       stack.append((mid+1,A,t,T,s,zlo,z))
    else:
       mid=(T+t)//2
       stack.append((a,A,t,mid,s,zlo,z))
       stack.append((a,A,mid+1,T,s,zlo,z))
 print('PASS',n,h,p,dict(stat),round(monotonic()-start,2),flush=True)
 return True
if __name__=='__main__':
 args=[v for v in sys.argv[1:]if not v.startswith('-')]
 if '--tasks' in sys.argv:
    for n in map(int,args or range(50,60)):
       assert 50<=n<=59
       for p in range((n-1)//2,-1,-1):
          print(f"{n}:{8}:{p}")
    raise SystemExit(0)
 assert __debug__ and args
 for arg in args:
    n,h,p=map(int,arg.split(':'))
    if not cover(n,h,p,'--debug' in sys.argv):raise SystemExit(1)
