from blocked_certificate import *
from shifted import *
def f(k,n):
 if n<k:return 0
 if n<=2*k-3:return choose2(n-k+2)
 return (n+1)**2//4-choose2(k)
def initial(n,k):
 N=n-1
 cols=0
 for d in range(1,N//2+1):
  w=N//d
  cols+=regular_cap(w+1)
 return choose2(N)-choose2(N-k)+k+cols
def prelim(n,k,E):
 N=n-1
 return sum(min(f(k,N//d),E[min(N//d,len(E)-1)]-int(N//d>=4)) for d in range(1,N//k+1))
if __name__=='__main__':
 E=[i[0] for i in local(80)]
 for n in range(15,251):
  w=max([(prelim(n,k,E)+k-n,k) for k in range(3,(n+1)//2+1) if initial(n,k)>target(n)]or [(-1,0)])
  if n<46 or n%10==0:print(n,w)
