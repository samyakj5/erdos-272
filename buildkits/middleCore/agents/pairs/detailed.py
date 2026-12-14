from anchors import *
def block(q,x):return any(x%b==0 for b in q)
def ran(l,r,x,p,h): # unused
 return 0
@cache
def uncount(n,R,d,m,X,Y,a,b):
 L=n-1-R
 scores=[]
 for res in {x%d for x in X}:
  if gcd(res,d)!=m or any(y%d!=res for y in Y):continue
  l,r=(L+res)//d,(R-res)//d
  left=(a-res)//d;right=(b-res+d-1)//d
  C=tuple((x-res)//d for x in X if x%d==res)
  yy=tuple((x-res)//d for x in Y)
  scores.append(sum(1 for i in range(-l,left+1) for j in range(max(i+2,right),r+1) if any(i<=x<=j for x in C) and all(i<=y<=j for y in yy)))
 return max(scores,default=0)
@cache
def roots(l,r,g,X,u):
 # full through cells meeting B, pay missing primitive mixed
 out=[-10**9]*(r+1)
 for v in range(g,r+1):
  for x in range(l+1):
   valid=sum(1 for i in range(-x,1) for j in range(g,v+1) if j-i>=2 and any(i<=z<=j for z in X))
   absent=sum(1 for i in range(-x,0) for j in range(g,v+1) if gcd(i,j)==1 and not any(i<=z<=j for z in X))
   out[v]=max(out[v],u*valid+100*(absent-P(x,v)))
 return tuple(out)
@cache
def active(l,r,h,g,X,Y,MM,u,forced=()):
 rt=roots(l,r,g,X,u)
 idlemax=max(0,max(rt))
 if h<=0 or not X or max(X)<=0 or any(y<1 for y in Y):return idlemax
 hi=min([h,*Y]);lo=max([g,*Y])
 if forced:
  hi=max(hi,0)
 best=-10**9 if forced else idlemax
 P0=C
 def seg(a,b):return (P0[a][a]+P0[b][b]-2*P0[a][b])//2
 def valid(a,b):
  return b-a>=2 and any(a<=x<=b for x in X)
 # Y, pivot already encoded
 for p in range(1,hi+1):
  if forced and p<forced[0]:continue
  prefix=-10**9
  for q in range(g,r+1):
   prefix=max(prefix,rt[q])
   if q<lo:continue
   if forced and q>forced[-1]:continue
   invalid=0
   for x in range(1,p+1):
    for z in range(q,r+1):
     if not valid(x,z):
      gg=gcd(x-1,z+1)
      invalid+=u-100*int(gg==1 or block(MM,gg) or (x==3 and z==5 and p==5 and q==5))
   for a in range(1,p+1):
    if not valid(a,q) or (forced and a>forced[0]):continue
    left=seg(a-1,p-1)
    t=max(0,prefix+100*left)
    for b in range(q,r+1):
     bi=left+seg(q,b)+P0[p-1][b]-P0[p-1][q]-P0[a-1][b]+P0[a-1][q]
     t=max(t,rt[b]+100*bi)
     if not valid(p,b) or (forced and b<forced[-1]):continue
     score=u*(p+1-a)*(b+1-q)-invalid-100*bi+t
     best=max(best,score)
 return best
def refined(n,R,M,B,Y,u):
 N=n-1;L=N-R; k=3
 ds,odd,even=data(M,N//2)
 cnt=lambda q:L//q+R//q
 D=sum(choose2(cnt(q)) for q in odd)-sum(choose2(cnt(q)) for q in even)
 H=sum(cnt(x*z)*cnt(y*z) for x,y,z in combinations(M,3))
 bd=B[1]-B[0]
 maxscore=(-10**9,None)
 for piv in range(max(1,min(B)),min([max(B),*Y])+1):
  total=100*(H-D)
  for d in range(1,N//2+1):
   l,r=L//d,R//d
   if d in ds:
    val=uncount(n,R,d,valmod(d,M),B,Y,piv,piv)
    if d in M and not val:
     total=-10**9;break
    total+=u*val
   else:
    h=piv//d;g=(piv+d-1)//d
    X=tuple(x//d for x in B if x%d==0)
    YY=tuple(y//d for y in Y) if all(y%d==0 for y in Y) else (-1,)
    MM=tuple(q//gcd(q,d) for q in M)
    force=X if d==bd else ()
    total+=active(l,r,h,g,X,YY,MM,u,force)
  total-=u*(n+N//4-len(Y))+(u-100)*choose2(N-k)
  maxscore=max(maxscore,(total,piv))
 return maxscore
if __name__=='__main__':
 import json
 from pathlib import Path
 Pth=Path('states.json')
 if not Pth.exists():
  out=[]
  for n in range(15,28):
   for _,k,R,M,*_ in mixed_check(n):
    for score,B,Y,v in anchored_check(n,k,R,M):
     out.append((n,R,M,B,Y))
  Pth.write_text(json.dumps(out))
 data_rows=json.loads(Pth.read_text())
 print(len(data_rows))
 remains=[]
 for n,R,M,B,Y in data_rows:
  state=n,R,tuple(M),tuple(B),tuple(Y)
  for u in (115,100,130):
   result=refined(*state,u)
   if result[0]<=0: break
  else:
   remains.append(state)
   if len(remains)<15:print(state,result)
 print(len(remains),active.cache_info(),roots.cache_info())
 Path('remaining.json').write_text(json.dumps(remains))
