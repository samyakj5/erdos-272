"""Joint size-six witness and intersection calculations."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libsoft425.so'))
def get(f):return (f,lib)
I=ct.c_int


run=ct.CFUNCTYPE(I,*(I,)*10,P,P)(get('sound'))
exact=ct.CFUNCTYPE(I,I,P)(get("exactbound"))
direct=ct.CFUNCTYPE(I,*(I,)*8)(get('tracebound'))
@lru_cache(None)
def tax(n):
 x=[0]*(64*5)
 for h,row in enumerate([(4,2,5,2,1,0,0),(4,2,5,2,1,1,0),(4,2,5,2,2,2,0),(4,2,5,2,3,3,1),(4,2,5,2,3,2,2)]):
    for g,v in zip((6,10,12,18,24,30,42),row):
       x[64*h+g]=v
 return (I*len(x))(*x)
def cover(n,lo,h,p,k,dbg=False,limit=30000,baseonly=False):
 from collections import Counter
 from time import monotonic
 start=monotonic()
 stat=Counter();B=n*(n-1)//2+(n+3)//4
 assert __debug__ and 31<=n<=59 and 6<=lo<=h<=9 and k in (6,7) and 0<=2*p<n
 def trial(a,t,z,e,q,mode=0,goal=0):
    assert 0<=a<=p+1 and 0<=t<=n-p and (a==0)==(t==0) and min(z,e,q)>=0
    d=(I*16)(); d[15]=mode;d[14]=goal
    v=run(n,lo,h,p,k,a,t,z,e,q,tax(n),d)
    v0=tuple(d[:14])
    assert v==v0[0]//2 and v0[0]==max(v0[8:12]) and (v0[0]==0 or v0[0]==v0[2]+v0[3])
    return v,v0
 def short(a,t):
    return sum(max(0,min(t,k-1-i))for i in range(min(k-1,a)))
 def axis(a,t):
    return min(a,k-1)+min(t,k-1)-1
 def zlimit(a,A,t,T,q):
    hi=min((A-1)*(T-1),q-axis(a,t))
    if hi<=0:return hi
    while True:
       core=sum((a-i)*(t-j)>hi or not i or not j for i in range(min(k-1,a))for j in range(min(k-1-i,t)))
       other=q-core
       if other>=hi:return hi
       hi=other
 R,X=trial(0,0,0,0,0)
 if R+28>B:R,X=trial(0,0,0,0,0,3,2*(B-25)+1)
 print('base',n,lo,h,p,k,R,B,B-R,X,flush=True)
 if R>B:return False
 if baseonly:return True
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
    o=n+1-a-t
    if a==A and t==T and o<=4 and q<=max(36,130-40*o):
       extra=n+7 if k==6 else n
       goal=B-s-extra
       if goal>=0:
          v=direct(n,p,a,t,z,e,q,goal)
          stat['direct']+=1
          if v<=goal:
             nxt=B+1-v-extra
             stack.append((a,A,t,T,nxt,zlo,z))
             stat['directstep']+=1
             continue
    if 4*a*t>=A*T*3 or (A-a)+(T-t)<=3:
       stat['trials']+=1
       goal=2*(B-s)+1
       R,X=trial(a,t,z,e,q,0,goal)
       if R+s>B and a==A and t==T and a*t<500:
          stat['parity']+=1
          R,X=trial(a,t,z,e,q,1,goal)
       if R+s>B and a==A and t==T and o<=7 and z-zlo<=80:
          d=(I*16)();prev=R
          R=exact(goal,d);X=tuple(d[:14])
          assert R<=prev and R==X[0]//2 and X[0]==max(X[8:12])
          stat['witness']+=1
          if R+s<=B:stat['witnessstep']+=1
       if R+s>B and a==A and t==T and z-zlo<=8:
          stat['third']+=1
          R,X=trial(a,t,z,e,q,2,goal)
       if R+s>B and a==A and t==T and z==zlo and h>k:
          stat['filter']+=1
          R,X=trial(a,t,z,e,q,3,goal)
       if R+s>B and a==A and t==T and z==zlo and o<=8 and k==6:
          d=(I*16)();prev=R;d[15]=1
          R=exact(goal,d);X=tuple(d[:14])
          assert R<=prev and R==X[0]//2 and X[0]==max(X[8:12])
          stat['hard']+=1
          if R+s<=B:stat['hardstep']+=1
       if R+s>B and a==A and t==T and ((z-zlo<=22 and o<=3 and q<=170) or (z-zlo<=12 and o<=4 and q<=115) or (z==zlo and o<=7)):
          shortbound=n if k==7 else 0 if X[13]<=goal else 6 if X[12]<=goal else n+7
          # No direct test with this reduced short bound has been tried yet.
          if shortbound>=0:
             goal2=B-s-shortbound
             if goal2>=0:
                v=direct(n,p,a,t,z,e,q,goal2)
                stat['alt']+=1
                if v<=goal2:
                   R=v+shortbound
                   if shortbound==0:R=max(R,X[13]//2)
                   if shortbound==6:R=max(R,X[12]//2)
                   stat['altsuccess']+=1
       nxt=B-R+1
       if dbg or stat['trials']%100==0:print('trial',n,lo,h,p,k,a,A,t,T,s,q,zlo,z,nxt,X,dict(stat),round(monotonic()-start,2),flush=True)
       if nxt>A*T-short(A,T):stat['cert']+=1;continue
       if nxt>s:
          stack.append((a,A,t,T,nxt,zlo,z))
          stat['step']+=1
          continue
    stat['split']+=1
    if a==A and t==T:
       if z<=zlo or stat['trials']>=limit:
          print('miss',n,lo,h,p,k,a,A,t,T,s,q,zlo,z,nxt,X,dict(stat),round(monotonic()-start,2),flush=True)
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
 print('PASS',n,lo,h,p,k,dict(stat),round(monotonic()-start,2),flush=True)
 return True
if __name__=='__main__':
 args=[v for v in sys.argv[1:]if not v.startswith('-')]
 assert __debug__ and args
 status=[cover(*map(int,x.split(':')),dbg='--debug'in sys.argv,baseonly='--base'in sys.argv) for x in args]
 if not all(status):raise SystemExit(1)
