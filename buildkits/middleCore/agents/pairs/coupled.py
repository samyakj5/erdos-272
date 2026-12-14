from agg import *
from math import lcm
E=[[]]+[list(map(int,l.split())) for l in open('profile.txt')]
@cache
def cliques(R,t):
 out=[]
 def f(a,b):
  if not b:
   out.append(tuple(a));return
  pivot=max(b,key=lambda u:sum(lcm(u,x)<=R for x in b))
  for y in list(b):
   if y==pivot or lcm(y,pivot)>R:
    f(a+[y],[x for x in b if x!=y and lcm(x,y)<=R])
    b.remove(y)
 f([],list(range(1,t+1)))
 return tuple(G for G in out if not any(set(G)<set(H) for H in out))
def calc(n,k,R,M=()):
 N=n-1;L=N-R;w=min(L,R)//2
 vals={}
 for d in range(1,R//k+1):
  r=R//d
  vals[d]=min(f(k,r),E[r][1+2*(min(35,k)-3)+int(bool(M))]-int(d<=w))
 opt=max((sum(vals[d] for d in G),G) for G in cliques(R,R//k))
 return opt[0]+k-n-N//4+w,opt[1]
if __name__=='__main__':
 for n in range(15,201):
  zs=[(calc(n,k,R)[0],k,R,calc(n,k,R)[1]) for k in range(3,(n+1)//2+1) if initial(n,k)>target(n) for R in range(k,n)]
  z=max(zs or [(0,)])
  if n<45 or n%5==0:print(n,z,max([q[1] for q in zs if q[0]>0]or [0]))
