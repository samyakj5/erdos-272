from coupled import *
from math import gcd
C=coprime_prefix(102)
def P(l,r):
 return (C[l][l]+C[r][r]-(l>0)-(r>0))//2+C[l][r]
scales=[100,105,110,115,120,125,130,140,150]
@cache
def profile(u):
 return [[]]+[list(map(int,l.split())) for l in open(f'prof{u}.txt')]
@cache
def idle(l,r,u):
 if min(l,r)<0:return 0
 cost=(l+1)*(r+1)-1-(l>0)-(r>0)
 return max(0,u*cost-100*P(l,r),idle(l-1,r,u),idle(l,r-1,u))
@cache
def inactive(n,R,u):
 return sum(idle((n-1-R)//d,R//d,u) for d in range(1,(n+1)//2))
def check(n,k,R,u,clique=True):
 N=n-1;L=N-R
 E=profile(u)
 vals=[0]
 for d in range(1,R//k+1):
  r=R//d;l=L//d
  vals.append(max(0,min(u*f(k,r),E[r][1+2*(min(30,k)-3)]-idle(l,r,u))))
 if clique:opt=max((sum(vals[d] for d in G),G) for G in cliques(R,R//k))
 else:opt=sum(vals),()
 slack=u*(n-k+N//4)+(u-100)*choose2(N-k)
 return opt[0]+inactive(n,R,u)-slack,opt[1]
def survey():
 fails=[]
 for n in range(15,101):
  zs=[]
  for k in range(3,(n+1)//2+1):
   if initial(n,k)<=target(n): continue
   for R in range(k,n):
    z=check(n,k,R,100,False)
    if z[0]<=0:continue
    z=min((check(n,k,R,u),u) for u in scales)
    if z[0][0]>0:zs.append((z[0][0],k,R,z[0][1],z[1]));fails.append((n,k,R))
  if zs:print(n,max(zs),len(zs),max(z[1] for z in zs))
 print('total',len(fails));return fails
if __name__=='__main__':survey()
