"""h=k=6. Positive arms use the Lever487 star order, Gust, and the triple-supply cap."""
import sys
from pathlib import Path
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here))
modes={4:[41,42,43],5:[51,52,53,54],6:[62,63,64]}
modes[9]=modes[4]+modes[5]+modes[6]
modes[10]=[20,30]+modes[9]
def reserve(n,h):
    return max({20:n+7,30:n+6,41:1,42:n+3,43:n-3,51:1,52:n-2,53:6,54:n-4,62:0,63:0,64:0,65:0}[i]for i in modes.get(h,[h]))
def bill(n,h,X):
    b=parts(n,X)
    return (X[0]+max(b[i]for i in modes.get(h,[h])))//2
def trial(n,h,p,a,t,z,e,q):
    X=info(n,p,a,t,z,e,q,5 if a==0 else 0)
    return bill(n,h,X),X
def short(a,t):return sum(max(0,min(t,5-i))for i in range(min(5,a)))
def axis(a,t):return min(a,5)+min(t,5)-1
import tricap6, tririse6

import fir6, flare
from project487 import parts as previous
def parts(n,X):
    return {**previous(n,X),20:X[13]+2*(n+7),30:X[14]+2*(n+6)}


import sumac6
from gust489 import info,recolor,beta as gust
def zlimit(a,A,t,T,q):
    hi=min((A-1)*(T-1),q-axis(a,t))
    if hi<=0:return hi
    while True:
       core=sum((a-i)*(t-j)>hi or not i or not j for i in range(min(5,a))for j in range(min(5-i,t)))
       other=q-core
       if other>=hi:return hi
       hi=other
def cover(n,h,p,dbg=False,maxtrials=60000):
 from collections import Counter
 from time import monotonic
 start=monotonic()
 stat=Counter();B=n*(n-1)//2+(n+3)//4
 R,X=trial(n,h,p,0,0,0,0,0)
 if R>B:
    goal=2*B+1-max(parts(n,X)[i]for i in modes.get(h,[h]))
    if goal>0:
       x0,marks=fir6.solve(n,p,0,0,0,0,0,goal,rounds=6,mod=6,limit=0)
       if x0>goal:
          x0,marks=fir6.solve(n,p,0,0,0,0,0,goal,rounds=8,mod=12,limit=7000)
       X=(min(X[0],x0),)+X[1:];R=bill(n,h,X)
       print('CRT',n,h,p,goal,x0,flush=True)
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
       if nxt>s and (a!=A or t!=T):
          stack.append((a,A,t,T,nxt,zlo,z))
          stat['step']+=1
          continue
    stat['split']+=1
    if a==A and t==T:
       o=n+1-a-t
       # For this exact rectangle, q is determined by s.
       # Use monotone upper bounds for all possible q'<=q.
       lo=max(short(a,t),zlo+sum(i==0 or j==0 or (a-i)*(t-j)>z for i in range(min(a,5))for j in range(min(5-i,t))))
       assert lo<=q
       scenario=parts(n,X)
       maxchi=X[0]
       forced=sum(i==0 or j==0 or (a-i)*(t-j)>z for i in range(min(a,5))for j in range(min(5-i,t)))
       pool=tririse6.pool(n,p,a,t,4)
       assert lo>=forced and all(x<=y for x,y in zip(pool,pool[1:]))
       nn,loss=tririse6.rates(n,p,a,t,z,e,q,16)
       extra=loss[16,10]
       bills=[(i,reserve(n,i),tririse6.short(n,i,16)) for i in modes[h]]
       ceiling=[maxchi]*(q+1)
       def cost(v):return pool[min(v-forced,z)]+extra
       def fg():
          b=B+1-s
          return min(max(2*b-1-scenario[i],(16*b-1-cost(q)-d)//6) for i,r,d in bills)
       def probe(chi,v):
          c=6*chi+cost(v)
          return max(min((chi+scenario[i])//2,(c+d)//16) for i,r,d in bills)
       def nexts():
          if min(maxchi,ceiling[q])>g:return s
          v=q
          while v>=lo:
             chi=min(maxchi,ceiling[v])
             u=B+1-probe(chi,v)
             if u<=a*t-v:return a*t-v
             v=a*t-u
          return a*t-lo+1
       def joint(bounds):
          for v in range(q,lo-1,-1):
             chi=min(maxchi,ceiling[v])
             if any(min((chi+scenario[i])//2,bounds[v]+r,(6*chi+cost(v)+d)//16)+a*t-v>B for i,r,d in bills):
                return a*t-v
          return a*t-lo+1
       def left():
          chi=min(maxchi,ceiling[q])
          return max(r for i,r,d in bills if min((chi+scenario[i])//2,(6*chi+cost(q)+d)//16)+s>B)
       def push(u):
          assert u>s
          stack.append((a,A,t,T,u,zlo,z))
       g=fg()
       nxt=nexts()
       if nxt>s:push(nxt);stat['skip']+=1;continue
       if g>0 and X[12]<=65000:
          m=2 if X[12]>15000 or g-maxchi>-5 else 6
          depth=0 if z-zlo>45 else 5
          limit=m if depth==0 else (40 if z>zlo else 100)
          V,d0=sumac6.spectrum(n,p,a,t,z,e,q,g,zlo,m,depth,limit,0 if z>zlo else 1,4,3)
          stat['cover']+=1
          ceiling=list(map(min,ceiling,V));assert all(x<=y for x,y in zip(ceiling,ceiling[1:]))
          nxt=nexts()
          if nxt>s:push(nxt);stat['skip']+=1;continue
          if (m==2 or z==zlo) and X[12]<28000:
             V,d0=sumac6.spectrum(n,p,a,t,z,e,q,g,zlo,6,7,36 if z>zlo else 120,1,2,1)
             stat['cover']+=1
             ceiling=list(map(min,ceiling,V));assert all(x<=y for x,y in zip(ceiling,ceiling[1:]))
             nxt=nexts()
             if nxt>s:push(nxt);stat['skip']+=1;continue
       if z==zlo or (ceiling[q]<=g+64 and z-zlo<=60):
          for depth in ([1,2] if z==zlo else [1]):
             win=gust(n,p,a,t,z,e,q,deep=depth)
             stat['wing']+=1
             for i in win:scenario[i]=min(scenario[i],win[i])
             g=fg()
             nxt=nexts()
             if nxt>s:break
          if nxt>s:push(nxt);stat['winstep']+=1;continue
       if o<=12 and ((o<=7 and z<=110 and e<=100) or (o>=8 and z<=55 and e<=64) or (e<=35 and z<=195) or z==zlo):
          depths=([2,22,32] if o<=2 else [2,3,22,32,23,33] if o<=8 else [3,23,33])
          if z>zlo:depths=depths[:1]
          for depth in depths:
             goal=B-s-left()
             if goal<0:break
             bounds,mk=flare.spectrum(n,p,a,t,z,e,q,goal,depth)
             stat['flare'+str(depth)]+=1
             if bounds:
                nxt=joint(bounds)
                if nxt>s:break
          if nxt>s:
             push(nxt);stat['flareok']+=1;continue
       if z==zlo or (z<=zlo+4 and o>=8):
          maxchi=min(maxchi,recolor(4))
          nxt=nexts()
          if nxt>s:push(nxt);stat['remix']+=1;continue
          goal=g
          if goal>0:
             for mod in ((6,12) if z==zlo else (6,)):
                cap,marks=fir6.solve(n,p,a,t,z,e,q,goal,rounds=6 if z==zlo else 2,mod=mod,limit=5000 if z==zlo else 0)
                stat['fir']+=1
                if cap<=goal:break
             maxchi=min(maxchi,cap)
             nxt=nexts()
             if nxt>s:push(nxt);stat['prune']+=1;continue
       if z<=zlo or stat['trials']>=maxtrials:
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
    assert 35<=n<=53 and h==10 and 0<=2*p<n
    if not cover(n,h,p):raise SystemExit('OPEN '+arg)


