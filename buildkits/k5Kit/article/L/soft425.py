"""Cases with a row shorter than five or a partial witness."""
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
direct=ct.CFUNCTYPE(I,*(I,)*8)(get('tracebound'))
@lru_cache(None)
def tax(n):
 x=[0]*(64*5)
 for h,row in enumerate([(4,2,5,2,1,0,0),(4,2,5,2,1,1,0),(4,2,5,2,2,2,0),(4,2,5,2,3,3,1),(4,2,5,2,3,2,2)]):
    for g,v in zip((6,10,12,18,24,30,42),row):
       x[64*h+g]=v
 for g in range(64):x[g]=int(3*g<n)+int(4*g<n)if g in (6,12)else 0
 return (I*len(x))(*x)
def trial(n,h,p,a,t,z,e,q,mode=0,target=0):
 assert __debug__ and 31<=n<=49 and 6<=h<=8 and 0<=p<n and 0<=a<=p+1 and 0<=t<=n-p and (a==0)==(t==0) and min(z,e,q)>=0
 d=(I*16)(); d[15]=mode;d[14]=target;value=run(n,h,p,a,t,z,e,q,tax(n),d)
 return value,tuple(d)
def short(a,t):return sum(max(0,min(t,4-i))for i in range(min(4,a)))
def axis(a,t):return min(a,4)+min(t,4)-1

def zlimit(a,A,t,T,q):
    hi=min((A-1)*(T-1),q-axis(a,t))
    if hi<=0:return hi
    while True:
       core=sum((a-i)*(t-j)>hi or not i or not j for i in range(min(4,a))for j in range(min(4-i,t)))
       other=q-core
       if other>=hi:return hi
       hi=other
def cover(n,h,p,dbg=False,limit=30000):
 from collections import Counter
 from time import monotonic
 start=monotonic()
 stat=Counter();B=n*(n-1)//2+(n+3)//4
 R,X=trial(n,h,p,0,0,0,0,0)
 if R+34>B:R,X=trial(n,h,p,0,0,0,0,0,4,2*(B-34)+1)
 print('base',n,h,p,R,B,B-R,X,flush=True)
 if R>B:return False
 # Required number s of actual ordinary members with length at least five.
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
    if a==A and t==T and n+1-a-t<=6 and (q<=35 or z==zlo or (q<=75 and z<=35)):
       extra=n+2;goal=B-s-extra
       if goal>=0:
          v=direct(n,p,a,t,z,e,q,goal)
          stat['direct']+=1
          if v<=goal:
             nxt=B-v-extra+1
             if nxt>A*T-short(A,T):stat['cert']+=1;continue
             stat['directstep']+=1
             stack.append((a,A,t,T,nxt,zlo,z))
             continue
    if 4*a*t>=A*T*3 or (A-a)+(T-t)<=3:
       stat['trials']+=1
       target=2*(B-s)+1
       mode=int(n<=39 and a==A and t==T)
       R,X=trial(n,h,p,a,t,z,e,q,mode,target)
       if R+s>B and not mode and (a==A and t==T or a*t>=500):
          stat['parity']+=1
          R,X=trial(n,h,p,a,t,z,e,q,1,target)
       if R+s>B and a==A and t==T and z-zlo<=4:
          stat['third']+=1
          R,X=trial(n,h,p,a,t,z,e,q,2,target)
       if R+s>B and a==A and t==T and z==zlo:
          stat['condition']+=1
          R,X=trial(n,h,p,a,t,z,e,q,3,target)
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
    for n in map(int,args or range(31,50)):
       assert 31<=n<=49
       for p in range((n-1)//2,-1,-1):
          print(f"{n}:{6 if n<=33 else 7 if n<=42 else 8}:{p}")
    raise SystemExit(0)
 assert __debug__ and args
 for arg in args:
    n,h,p=map(int,arg.split(':'))
    if not cover(n,h,p,'--debug' in sys.argv):raise SystemExit(1)
