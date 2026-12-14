from mixed import *
@cache
def rectcount(l,r,X,Y):
 # Grid [−l,r], X mandatory at least one, Y mandatory all (optional).
 # Through c permitted if y omitted? for absolute regular upper Y only for unaligned, or all-overrides.
 return max((sum(1 for a in range(-l,p+1) for b in range(max(p,a+2),r+1)
                 if any(a<=x<=b for x in X) and all(a<=x<=b for x in Y))
             for p in range(-l,r+1)),default=0)
@cache
def gridweights(n,R,d,m,B,Y):
 L=n-1-R;N=n-1
 # m=target gcd, if equal d then aligned grid.
 scores=[]
 for residue in {x%d for x in B}:
  if gcd(residue,d)!=m:continue
  if m<d and any(x%d!=residue for x in Y):continue
  l,r=(L+residue)//d,(R-residue)//d
  if l+r<2:continue
  X=tuple((x-residue)//d for x in B if x%d==residue)
  yy=tuple((x-residue)//d for x in Y) if m<d else ()
  scores.append(rectcount(l,r,X,yy))
 return max(scores,default=0)
def triples(n,R,M):
 N=n-1
 for d in range(1,N//2+1):
  m=valmod(d,M)
  for x in range(-N+R,R-2*d+1):
   if gcd(x,d)!=m or m==d and x<=0:continue
   yield x,x+d,x+2*d
def anchored_check(n,k,R,M):
 N=n-1;L=N-R
 assert k==3
 ds,odd,even=data(M,N//2)
 cnt=lambda q:L//q+R//q
 D=sum(choose2(cnt(q)) for q in odd)-sum(choose2(cnt(q)) for q in even)
 H=sum(cnt(x*z)*cnt(y*z) for x,y,z in combinations(M,3))
 assert D>=H
 flaws=[]
 for B in triples(n,R,M):
  allowed=tuple(x for x in B if x>0 and all(gcd(x,q)==valmod(q,M) for q in M))
  for s in range(len(allowed)+1):
   for Y in combinations(allowed,s):
    values=[0]+[gridweights(n,R,d,valmod(d,M),B,Y) for d in range(1,N//2+1)]
    if any(values[q]==0 for q in M):continue
    if sum(values)+choose2(N)-choose2(N-k)+s<=target(n):continue
    def penalty(u):
     E=profile(u)
     ans=100*(H-D)
     for d,val in enumerate(values[1:],1):
      if d in ds:ans+=u*val;continue
      l,r=L//d,R//d
      idlecost=idle(l,r,u)
      active=0
      if r>=k and (not Y or all(y%d==0 for y in Y)) and val>0:
       active=min(E[r][1+int(bool(M))],profile(100)[r][1+int(bool(M))]+(u-100)*val)
      ans+=min(max(idlecost,active),u*val)
     return ans-u*(n+N//4-s)-(u-100)*choose2(N-k)
    cost=min(penalty(u) for u in scales)
    if cost>0:flaws.append((cost,B,Y,sum(values)))
 return flaws
def run(n):
 fails=mixed_check(n)
 left=[]
 for _,k,R,M,*z in fails:
  p=anchored_check(n,k,R,M)
  if p:left.append((max(p),k,R,M,len(p)))
 if left:print(n,len(left),max(left),sum(x[-1] for x in left))
 return left
if __name__=='__main__':
 for n in range(15,28):run(n)
