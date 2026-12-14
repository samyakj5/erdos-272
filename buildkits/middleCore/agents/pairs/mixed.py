from comb import *
def valmod(d,M):
 u=d
 for q in M:
  if d%q==0:
   p=next(p for p in primes if q%p==0)
   while u%q==0:u//=p
 return u
@cache
def grid_max(n,R,d,m):
 L=n-1-R
 return max((R-x)//d+(L+x)//d+1 for x in range(1,d) if gcd(x,d)==m)
def estimate(n,k,R,u,M=(),clique=False,relax_anchors=False):
 N=n-1;L=N-R;t=N//(k-1)
 E=profile(u)
 ds,odd,even=data(M,t)
 cnt=lambda q:L//q+R//q
 D=sum(choose2(cnt(q)) for q in odd)-sum(choose2(cnt(q)) for q in even)
 H=sum(cnt(x*z)*cnt(y*z) for x,y,z in combinations(M,3))
 goal=u*(n+N//4)+(u-100)*choose2(N-k)
 km={d:grid_max(n,R,d,valmod(d,M)) for d in ds}
 if any(km[q]<k for q in M):return -1,()
 penalty=min(0,H-D) # all blockers selected
 if D<H:M=()
 bcost=u*sum(f(k,km[d]) for d in ds)+100*penalty
 bcost+=inactive(n,R,u)-sum(idle(L//d,R//d,u) for d in range(1,N//2+1) if any(d%q==0 for q in M))
 vals=[0]
 for d in range(1,R//k+1):
  r=R//d;l=L//d
  free=idle(l,r,u)
  val=max(0,min(u*f(k,r),E[r][1+2*(min(30,k)-3)+int(bool(M))]-free))
  vals.append(0 if d in ds else val)
 upper=sum(vals)+u*min(k,1+(R-1)//lcm(*M))
 if not clique or upper+bcost<=goal:return upper+bcost-goal,()
 # s = 0 or common point
 opt=max((sum(vals[d] for d in G),G,0) for G in cliques(R,R//k))
 for x in range(1,R+1):
  Hh=tuple(d for d in range(1,len(vals)) if x%d==0 and d not in ds)
  if not Hh:continue
  val=sum(vals[d] for d in Hh)
  # s positive requires H subset of divisors of some x, s<=k. For larger s can use x<=R/s.
  s=min(k,R//x,1+(R-1)//lcm(x,*M))
  opt=max(opt,(val+u*s,Hh,s))
 return opt[0]+bcost-goal,opt[1:]

def mixed_check(n,verbose=False):
 outs=[];N=n-1
 for k in range(3,(n+1)//2+1):
  if initial(n,k)<=target(n):continue
  for M in [()]+families(N//(k-1)):
   for R in range(k,n):
    if estimate(n,k,R,100,M)[0]<=0:continue
    z=min((estimate(n,k,R,u,M,True),u) for u in scales)
    if z[0][0]>0:outs.append((z[0][0],k,R,M,z[0][1],z[1]))
 if outs and verbose:print(n,len(outs),max(outs),max(z[1] for z in outs))
 return outs
if __name__=='__main__':
 for n in range(15,26):mixed_check(n,True)
