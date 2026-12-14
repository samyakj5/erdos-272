from blocked import *
from math import gcd
@cache
def intervals(n):
 return [None]+[[(a,b) for a in range(n) for b in range(a+2*d,n,d)] for d in range(1,(n+1)//2)]
def contains(x,a,b,d): return a<=x<=b and ((x-a)%d==0)
def caps(n,c,x,y,unaligned=True):
 rows=[]
 for d,interval in enumerate(intervals(n)):
  if not d: continue
  valid=[(a,b) for a,b in interval if (contains(x,a,b,d) or contains(y,a,b,d)) and (not unaligned or (a-c)%d or a<=c<=b)]
  if not valid:rows.append(0);continue
  cnt=[0]*n
  for a,b in valid:
   for i in range(a,b+1,d):cnt[i]+=1
  rows.append(max(cnt))
 return rows

def max_ordinary(n,c,x,y):
 return sum(1 for a,b in intervals(n)[1] if a<=c<=b and a<=x<=b and (y is None or not a<=y<=b))
def extra(n,c,x,y):
 m=abs(c-x)
 left=min(c,x)
 right=n-1-max(c,x)
 # overcount exterior obstacles by 2 * sum over h (#primes q with hq | m)-1
 def sum0(b):
  return sum(max(0,sum(1 for p in PRIMES if m%(p*h)==0)-1)
       for h in range(1,m) if m%h==0 and m//h<=b)
 return sum0(left)+sum0(right)
def cost(n,c,x,y):
 return max(n-2-(y!=None),max_ordinary(n,c,x,y)+extra(n,c,x,y))
def bound(n,c,x,y):
 rows=caps(n,c,x,y)
 s=sum(rows)
 z=min(cost(n,c,x,None)+cost(n,c,y,x),cost(n,c,y,None)+cost(n,c,x,y))
 return s-rows[0]+z+3,(s,rows[0],z)
if __name__=='__main__':
 for n in range(5,32):
  ans=pair(n)+(n+3)//4
  scores=[(bound(n,c,x,y),(c,x,y)) for c in range((n+1)//2) for x in range(n) for y in range(x+1,n) if c not in (x,y) and (c-x)%(y-x)]
  z=max(scores)
  print(n,ans,z,sum(k[0][0]>ans for k in scores))
def over(n,c,x):
 m=abs(c-x)
 left=min(c,x);right=n-1-max(c,x)
 return sum(max(0,sum(1 for h in range(1,m) for p in PRIMES if m%(h*p)==0 and m//h<=side)-1) for side in (left,right))
def rect(n,c,x):
 a=min(c,x);b=max(c,x)
 return (a+1)*(n-b)-(b-a==1)
def cost2(n,c,x):
 return max(n-2-rect(n,c,x),over(n,c,x))
def simple(n,c,x,y):
 wx=rect(n,c,x);wy=rect(n,c,y)
 ab=[c,x,y]
 both=(min(ab)+1)*(n-max(ab))
 h=min(cost2(n,c,x),cost2(n,c,y))
 return a(n)-f(n)+wx+wy-both+h+n-3+n-1
