from localtraces import *
def ok(a,b):return a==b or a&b and ap(a&b)
def aps(n=13):
 return [seq(x,d,t)for t in range(2,n+1)for d in range(1,(n-1)//(t-1)+1)for x in range(1,n-(t-1)*d+1)]
def vec(S):return {r:1 for r in [0]+[1<<(i-1) for i in pts(S)]+[block(ij) for ij in combinations(pts(S),2)]}
def add(a,b,r,mod):
 for k,z in b.items():
  f=(a.get(k,0)+r*z)%mod
  if f:a[k]=f
  elif k in a:del a[k]
def gen(A,mod=1009):
 basis={};R=[]
 for s in A:
  y=vec(s);x={s:1}
  while y:
   k=max(y)
   if k not in basis:
    r=pow(y[k],-1,mod)
    basis[k]=({i:z*r%mod for i,z in y.items()},{i:z*r%mod for i,z in x.items()})
    break
   z,c=basis[k]
   r=-y[k]
   add(y,z,r,mod);add(x,c,r,mod)
  else:R.append(x)
 return R
def pivots(k=3):
 A=[s for s in aps()if s.bit_count()>=k]
 R=gen(A);print(len(R))
 for r in R:
  print(' '.join(('-' if t==1008 else '' if t==1 else str(t)+'*')+name(s) for s,t in r.items()))
if __name__=='__main__':pivots()
