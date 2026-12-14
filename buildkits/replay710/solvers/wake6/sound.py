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
# Joint supply of non-AP triples and nonordinary regular savings.
from math import gcd, comb
from itertools import accumulate
@lru_cache(None)
def phi(w):
   return sum(gcd(w,j)==1 for j in range(1,w+1))
def volume(n):
   return comb(n,3)-(n-1)**2//4
@lru_cache(None)
def prices(n,p):
   def places(d,r):
      return [(p-i,j-p,min(4,phi((j-i)//d))) for i in range(r,p+1,d)
              for j in range(i+6*d,n,d) if j>=p]
   allplans=[]
   for r in range(12):
      charge=0;inside=[]
      for d in range(2,(n-1)//5+1):
         if 12%d:
            b=gcd(d,12)
            charge+=max(4*len(places(d,i))for i in range(r%b,d,b))
         else:
            hits=places(d,r%d)
            charge+=4*len(hits)
            inside.extend(hits)
      allplans.append((charge,inside))
   return allplans
@lru_cache(300)
def supply(n,p,a,t):
   assert 1<=a<=p+1 and 1<=t<=n-p
   outside=volume(n)-volume(a+t-1)
   core=[(i+j-1-int((i+j)%2==0))if i and j else 0
        for i in range(a)for j in range(t)]
   pool=[]
   for score,choices in prices(n,p):
      v=core[:];base=outside+score
      for i,j,w in choices:
         if i>=a or j>=t:base-=w
         elif i and j:v[i*t+j]-=w
      assert base>=0 and min(v)>=0
      pool.append(tuple(accumulate(sorted(v,reverse=True),initial=base)))
   return tuple(map(max,zip(*pool)))
pricechi=ct.CFUNCTYPE(I)(get("pricechi"))
shapes=ct.CFUNCTYPE(I,I,I,I,P)(get("shapes"))
rooted=ct.CFUNCTYPE(I,I,I,P)(get("rooted"))
jointarea=ct.CFUNCTYPE(I,I,P)(get("jointarea"))
polish=ct.CFUNCTYPE(I,I,P)(get("polish"))
narrow=ct.CFUNCTYPE(I,I,P)(get("narrow"))
localize=ct.CFUNCTYPE(None,P,P,I)(get("localize"))
def local_d(n,D):
   d=(I*64)()
   localize(D,d,D[63])
   assert all(0<=d[i]<=D[i] for i in range(n+1))
   return d
def inventory(n,p,k,display=True):
   data=(I*36)()
   cost=shapes(n,p,7,data)
   assert data[29]==16 and sum(data[18:20])==0
   d=(I*64)()
   if k==6:
      extra=rooted(n,p,d)
      assert 0<=extra==max(d)
      d[n]=shapes(n,p,6,(I*36)())
   else:d[n]=cost
   for i in range(n):d[i]+=cost
   d[63]=cost
   if display:print('shapes',n,p,k,tuple(d[:n+1]),tuple(data),flush=True)
   return d
def area_value(n,p,k,a,t,z,q,s,limit,loss,R,X):
   # This calculation only runs at exact positive arms. The class bound
   # comes from the preceding trial, which exceeded the requested goal.
   D=supply(n,p,a,t)
   forced=sum(int(i==0 or j==0 or (a-i)*(t-j)>z)
        for i in range(min(a,k-1))for j in range(min(t,k-1-i)))
   assert 0<=z<=q and 0<=forced<=q
   # For K=6, all candidates with a positive reserve have bills X[13].
   # For K=7 every case has a reserve <= n.
   prev=q
   while True:
      j=min(z,prev-forced)
      v=jointarea(D[j],loss)
      nxt=min(prev,a*t-limit-1+v)
      if nxt==prev:break
      prev=nxt
      if prev<forced:break
   if prev==q:return R
   return min(R,limit+1+prev-a*t)


def cover(n,lo,h,p,k,dbg=False,limit=45000,baseonly=False):
 from collections import Counter
 from time import monotonic
 start=monotonic()
 stat=Counter();B=n*(n-1)//2+(n+3)//4
 assert __debug__ and 31<=n<=59 and 6<=lo<=h<=9 and k ==7 and 0<=2*p<n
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
 loss=inventory(n,p,k,False)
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
    if a==A and t==T and o<=3 and q<=35:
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
       loss1=loss
       goal=2*(B-s)+1
       R,X=trial(a,t,z,e,q,0,goal)
       if a==A and t==T:
          old=R
          R=area_value(n,p,k,a,t,z,q,s,B,loss1,R,X)
          if k==6 and R+s>B-12:
             loss1=local_d(n,loss)
             R=area_value(n,p,k,a,t,z,q,s,B,loss1,R,X)
          if R+s<=B and R<old:stat['area']+=1
       if R+s>B and a==A and t==T and z-zlo<=8:
          stat['parity']+=1
          R,X=trial(a,t,z,e,q,1,goal)
          old=R
          R=area_value(n,p,k,a,t,z,q,s,B,loss1,R,X)
          if R+s<=B and R<old:stat['area']+=1
       if R+s>B and a==A and t==T and o<=7 and z-zlo<=80:
          d=(I*16)();prev=R
          R=exact(goal,d);X=tuple(d[:14])
          assert R<=prev and R==X[0]//2 and X[0]==max(X[8:12])
          stat['witness']+=1
          if R+s<=B:stat['witnessstep']+=1
       if R+s>B and a==A and t==T and z-zlo<=80:
          d=(I*16)();prev=R;d[15]=int(o<=10 and z-zlo<=8)
          R=narrow(goal,d);X=tuple(d[:14])
          assert R<=prev and R==X[0]//2 and X[0]==max(X[8:12])
          stat['fleet']+=1
          if R+s<=B:stat['fleetstep']+=1
       if R+s>B and a==A and t==T and z-zlo<=8:
          stat['third']+=1
          R,X=trial(a,t,z,e,q,2,goal)
       if R+s>B and a==A and t==T and z-zlo<=8:
          R=area_value(n,p,k,a,t,z,q,s,B,loss1,R,X)
          if R+s<=B:stat['area']+=1
       if R+s>B and a==A and t==T and z==zlo and h>k:
          stat['filter']+=1
          R,X=trial(a,t,z,e,q,3,goal)
       if R+s>B and a==A and t==T and z==zlo and o<=12 and k==6:
          d=(I*16)();prev=R;d[15]=1
          R=exact(goal,d);X=tuple(d[:14])
          assert R<=prev and R==X[0]//2 and X[0]==max(X[8:12])
          stat['hard']+=1
          if R+s<=B:stat['hardstep']+=1
       if R+s>B and a==A and t==T and z==zlo:
          R=area_value(n,p,k,a,t,z,q,s,B,loss1,R,X)
          if R+s<=B:stat['area']+=1
       if R+s>B and a==A and t==T and ((z-zlo<=22 and o<=3 and q<=170) or (z-zlo<=12 and o<=4 and q<=115) or (z==zlo and o<=7)):
          shortbound=(31 if X[12]<=goal else n) if k==7 else 0 if X[13]<=goal else 6 if X[12]<=goal else n+7
          # No direct test with this reduced short bound has been tried yet.
          if shortbound>=0:
             goal2=B-s-shortbound
             if goal2>=0:
                v=direct(n,p,a,t,z,e,q,goal2)
                stat['alt']+=1
                if v<=goal2:
                   R=v+shortbound
                   if shortbound==0:R=max(R,X[13]//2)
                   if shortbound in (6,31):R=max(R,X[12]//2)
                   stat['altsuccess']+=1
       if R+s>B and a==A and t==T and z==zlo:
          d=(I*16)();prev=R
          R=polish(goal,d);X=tuple(d[:14])
          assert R<=prev and R==X[0]//2 and X[0]==max(X[8:12])
          stat['polish']+=1
          if R+s<=B:stat['polishstep']+=1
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
