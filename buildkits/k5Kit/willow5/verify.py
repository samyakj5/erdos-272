"""Synchronous size-five charge. Restrict to h=k=5 and branch codes 7,13,17,18."""
import ctypes as ct
import os, platform, sys
from pathlib import Path
from functools import lru_cache
P=ct.c_void_p
here=Path(__file__).resolve().parent
lib=ct.CDLL(str(here/'libbirch.so'))
def get(f):return (f,lib)
I=ct.c_int


sys.path.insert(0,str(here))
import basilarea as basil
import arnica, fir, junfast as juniper
import tax5 as pilothits
from math import comb
from time import monotonic
go=ct.CFUNCTYPE(I,*([I]*8+[P,P,I]))(get('birch'))
@lru_cache(None)
def tax(n,k):return (I*n)(*pilothits.items(n,2,k))
def info(n,k,p,a,t,z,e,q,rounds):
    assert 25<=n<=49 and k==5 and 0<=p<n and 0<=a<=p+1 and 0<=t<=n-p and (a==0)==(t==0) and min(z,e,q)>=0
    costs=(I*16)()
    assert go(n,k,p,a,t,z,e,q,tax(n,k),costs,rounds)==1
    return tuple(costs[:12])

trace=ct.CFUNCTYPE(I,*([I]*9+[P]))(get('asptrace'))
def atrace(*args):
    d=(I*4)()
    return trace(*args,d),*d[:2]
def reserve(n,h):
    return {2:n+2,3:n+1,4:n-2,5:5,6:n-2,7:n+2,8:1,9:n+1,10:n+1,11:5,12:0,13:n+2,14:n+1,15:n-2,16:0,17:n+2,18:0,19:n+2,20:n+1,21:n-2}[h]
recolor=ct.CFUNCTYPE(I,I)(get('remix'))
@lru_cache(None)
def borders(n):
    star=lambda w,i:pilothits.star(n,w,i)
    partial=pilothits.partial(n)
    many=max(star(5,0)+star(5,1)+star(2,2)+star(2,3),max(sum(star(5 if i<b else 5-b,i)for i in range(3))+star(1,3)for b in (1,2)))
    return {1:pilothits.duel(n,2,5,1),2:pilothits.duel(n,3,5,1),3:pilothits.duel(n,4,5,1),4:many,5:pilothits.duel(n,5,5,2),6:pilothits.duel(n,4,4,2),9:pilothits.duel(n,3,4,2),10:pilothits.duel(n,3,3,2),11:partial}
def bill(n,h,X):
    b={2:X[1],3:max(X[1:3]),4:X[4],5:max(X[2:4]),6:X[6],8:X[3],9:X[9],10:X[10],11:X[6],12:X[11],14:X[2],15:X[4],16:X[5]}.get(h,None)
    if h in (7,13,17,18,19,20,21):raw=max(reserve(n,l)+(X[0]+v)//2 for l,v in [(2,X[1]),(3,X[2]),(4,X[4]),(5,X[3])])
    else:raw=reserve(n,h)+(b+X[0])//2
    if h==17:raw=max(n+2+(X[0]+X[1])//2,n+1+(X[0]+X[2])//2)
    if h==18:raw=(X[0]+X[11])//2
    if h==19:raw=max(n+2+(X[0]+X[1])//2,n+1+(X[0]+X[2])//2,(X[0]+X[11])//2)
    if h==20:raw=n+1+(X[0]+X[9])//2
    if h==21:raw=max(n-2+(X[0]+X[2])//2,1+(X[0]+X[2])//2)
    if h==13:raw=max(raw,(X[0]+X[11])//2)
    return raw
def trial(n,h,p,a,t,z,e,q):
    X=list(info(n,5,p,a,t,z,e,q,10 if a==0 else 0))
    for i,v in borders(n).items():X[i]=min(X[i],v)
    return bill(n,h,X),tuple(X)
def short(a,t):return sum(max(0,min(t,4-i))for i in range(min(4,a)))
def axis(a,t):return min(a,4)+min(t,4)-1
import outer426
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
 if R>B:
    goal=2*B+1-max(2*bill(n,h,(0,)+X[1:]),2*bill(n,h,(1,)+X[1:])-1)
    if goal>0:
       C=arnica.ceiling(n,p,goal,rounds=5)
       X=(min(X[0],C),)+X[1:]; R=bill(n,h,X)
       print('CRT',n,h,p,goal,C,flush=True)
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
       o=n+1-a-t
       reduced=False
       chi=X[0]
       if nxt<=s and s-nxt<=40:
          pnew=recolor(2)
          chi=min(chi,pnew)
          Y=(pnew,)+X[1:]
          nxt=B-bill(n,h,Y)+1
          if nxt>s:
             stat['remix']+=1
             stack.append((a,A,t,T,nxt,zlo,z));continue
       if nxt<=s:
          goal=2*(B-s)+1-max(2*bill(n,h,(0,)+X[1:]),2*bill(n,h,(1,)+X[1:])-1)
          if goal>0:
             cap,marks=fir.solve(n,p,a,t,z,e,q,goal,rounds=0 if z>zlo else 4,mod=6,limit=0)
             stat['fir']+=1
             chi=min(chi,cap)
             if cap>goal and z==zlo:
                for mod in (12,):
                   cap,marks=fir.solve(n,p,a,t,z,e,q,goal,rounds=5,mod=mod,limit=400)
                   chi=min(chi,cap)
                   if cap<=goal:break
             nxt=B-bill(n,h,(cap,)+X[1:])+1
             if nxt>s:
                stat['prune']+=1
                stack.append((a,A,t,T,nxt,zlo,z));continue
       if nxt<=s and z<=zlo:
          pnew=basil.solve(n,p,a,t,z,e,q,rounds=4)[0]
          chi=min(chi,pnew)
          Y=(pnew,)+X[1:]
          nxt=B-bill(n,h,Y)+1
          if nxt>s:
             stat['area']+=1
             stack.append((a,A,t,T,nxt,zlo,z));continue
       if z==zlo:
          # Dynamically use just the short reserve of surviving indices.
          groups={7:(1,2,3,4),17:(1,2),18:(11,),13:(1,2,3,4,11)}[h]
          res={1:n+2,2:n+1,3:5,4:n-2,11:0}
          caps=[(res[j],res[j]+(chi+X[j])//2)for j in groups]
          assert max(v for _,v in caps)+s>B
          extra=max(b for b,v in caps if v+s>B)
          def apply(value):return max(min(value+b,v) for b,v in caps)
       if o<=8 and z<=zlo:
          for depth in [2,3] if o>=3 else [2]:
             value,*data=outer426.trial(n,p,p-a+1,p+t-1,z,e,q,s=5,m=5,j=5,depth=depth,target=B-extra-s)
             stat['outer'+str(depth)]+=1
             V=apply(value)
             if dbg:print('outer',n,h,p,a,t,z,q,depth,value,V,B-s,*data,flush=True)
             if s+V<=B:
                stack.append((a,A,t,T,B-V+1,zlo,z))
                reduced=True
                break
          if reduced:continue
          if o<=4:
             value,*data=atrace(n,p,p-a+1,p+t-1,z,e,q,5,B-extra-s)
             stat['trace']+=1
             V=apply(value)
             if dbg:print('trace',n,h,p,a,t,z,q,value,V,B-s,*data,flush=True)
             if s+V<=B:
                stack.append((a,A,t,T,B-V+1,zlo,z));continue
       if z==zlo and o<=7 and B-s-extra>0:
          for mod,rds,limit0 in [(1,0,0),(6,1,0),(12,8,20000),(12,18,250000)]:
             u,tok=juniper.solve(n,p,a,t,z,e,q,B-s-extra,5,rds,mod,limit0)
             u=apply(u)
             stat['graph']+=1
             if u+s<=B or tok[1]>=135000:break
          if u+s<=B:
             stat['jump']+=1
             stack.append((a,A,t,T,B-u+1,zlo,z));continue
       if z<=zlo and goal>0:
          cap,marks=fir.solve(n,p,a,t,z,e,q,goal,rounds=8,mod=60,limit=23000)
          if cap<=goal:
             stat['prune']+=1
             stack.append((a,A,t,T,B+1-bill(n,h,(cap,)+X[1:]),zlo,z))
             continue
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
 assert __debug__
 for arg in sys.argv[1:]:
    n,h,p=map(int,arg.split(':'))
    assert 25<=n<=49 and 0<=2*p<n and h in (13,17,18,7)
    if not cover(n,h,p): print('OPEN',n,h,p,flush=True);sys.exit(1)

