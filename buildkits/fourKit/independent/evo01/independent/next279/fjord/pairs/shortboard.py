from math import comb, isqrt
from functools import cache
MAX=700
def m(n):return max(0,(n+1)**2//4-3)
@cache
def M(n):return sum(m(1+(n-1)//d) for d in range(1,(n-1)//2+1))
def goal(n):return comb(n,2)+(n-1)//4
phi=list(range(MAX+1));ps=[]
for p in range(2,MAX+1):
 if phi[p]==p:
  ps.append(p)
  for j in range(p,MAX+1,p):phi[j]-=phi[j]//p
def A(k,l):q,r=divmod(k,l);return l*comb(q,2)+r*q
def shifted(k):
 return comb(k,2)-sum(comb((k+p-1)//p,2) for p in ps if p<k)+sum(comb(k//(2*p),2) for p in ps[1:] if 2*p<k)
@cache
def triple(cap):
 ss=[shifted(l) for l in range(MAX+1)]
 tb=[[10**9]*(1+cap) for _ in range(MAX+2)]
 for k in range(MAX,2,-1):
  a=0
  for l in range(k-1,1,-1):
   a+=phi[l]*A(k,l)
   t=min(k-l,cap)
   tb[k][t]=min(tb[k][t],max(a,(k-l)*ss[l]))
  for t in range(cap,0,-1):
   tb[k][t]=min(tb[k][t],tb[k+1][t],tb[k][t+1] if t<cap else 10**9)
 return tb
@cache
def excess(n,P):
 if P>=n-2:return 0
 w_best=max(range(n+1),key=lambda w:P*m(w)+comb(max(0,w-P),3)-comb(w,3))
 w=w_best
 return (P*(m(w)-m(n))+comb(max(0,w-P),3)+comb(n,3)-comb(w,3))//P
def small(n,h):
 N=n-1
 return (N-1)**2-(N-h)*(N-h-1)
def ceiling_sqrt(p,q):
 return 1+isqrt((p-1)//q)

def check(n,h,b):
 assert 150<=n<=700 and 1<=h<b<=n
 P=triple(1)[b][1]
 assert small(n,h)+excess(n,P)<=goal(n)-M(n), (n,h,b,P)

if __name__=='__main__':
 if not __debug__:
  raise RuntimeError("Use Python with assertions enabled")
 for n in range(150,701):
  check(n,n//25,ceiling_sqrt(4*n,1))
  if n>=250:
   check(n,43*n//1000,ceiling_sqrt(4*n,1))
   check(n,3*n//100,ceiling_sqrt(25*n,9))
 print("h, h2 checks passed for 150..700, with both sharper tests at 250..700.")
 for n in (250,300,400,500,600):
  h=3*n//100
  b=next(v for v in range(h+1,n) if small(n,h)+excess(n,triple(1)[v][1])<=goal(n)-M(n))
  print("n =",n," h <=",h," h2 >=",b)

