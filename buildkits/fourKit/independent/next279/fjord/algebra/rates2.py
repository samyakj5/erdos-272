"""Charge essentially full core-pair price on any one-label row."""
from clusters import *
import strong as point
from math import gcd
from functools import cache
QNEW={8:28,9:40,10:50,11:70,12:88,13:108,14:120,15:150,16:170,17:196}
@cache
def tables(k):
    q=QNEW[k]
    L=k-1;l=k-2;U=point.U
    basic=comb(L,2)
    sole=[0]*L
    for a in range(L-2,0,-1):
        priv=sum(gcd(i,j)<=a for i in range(a+1,a+L+1)
                 for j in range(i+1,a+L+1))
        sole[a]=max(sole[a+1],basic-priv)
    hub=[0]*l;mix=[0]*l
    other=U*comb(l,2)-U//2
    active=[v for v in range(l,point.MAX-1) if 2*point.shifted(v)<q]
    for a in range(l-2,0,-1):
        val=[point.individual(1,-a,s,2) for s in active]
        m=min([U*comb(l,2)]+[x[0] for x in val])
        p=min([U*comb(l,2)]+[x[1] for x in val])
        mix[a]=max(mix[a+1],2*(U*q-m-other))
        hub[a]=max(hub[a+1],mix[a],U*q-2*p)
    return sole,hub,mix

@cache
def halfprice(n,k):
    l=k-2
    q=QNEW[k]
    ret=0
    for d in range(2,(n-1)//(l-1)+1,2):
        B=point.bnd(n,d//2)
        if d*l<n:
            ret+=sum(max(0,B-2*(2*i-1)) for i in range(1,(l+1)//2+1))+B
        ret+=max(0, q-(2*comb(l,2)-2*(l//2)-4+l-3))*B
    if k==12:
        L=9
        ret+=20*sum((max(0,point.bnd(n,d)-L-1)+L-2)//(L-1)
                  for d in range(1,(n-1)//(L-1)+1))
    return ret

@lru_cache(100000)
def totalprice(n,k,D):
    sole,hub,mix=tables(k)
    l=k-2;U=point.U
    total=0
    for d in range(1,(n-1)//(l-1)+1):
        B=point.bnd(n,d)
        v=(B-3)//(l-3)
        cost=point.local(n,D,d,l,hub,False)
        if d>=2:
            leaf=point.local(n,D,d,l,mix,False)
            cost+=max(leaf,(d-1)*v*mix[1])
            if d>=3:cost=max(cost,3*leaf)
        total+=cost+2*U*point.local(n,D,d,l+1,sole,True)
    return (total+2*U-1)//(2*U)+halfprice(n,k)

def price_new(B,G,k,W,nextsize=False):
    N=B.N;M=B.M;q=QNEW[k]
    region=projected(N,M,G)
    if not region:return -1
    V,D=region
    base=basecost(N,M,B.K,q)
    extra=(q-comb(k-1,2))*W+totalprice(M,k,D)
    if nextsize:extra+=2*q
    return 4*((V+extra-base)//q+2)+1

def pricing(B,G):
    X=Geometry(B,G,2)
    k=B.lower()
    w=X.near(1)
    v=price_new(B,G,k,w,B.branch==2)
    return (v+B.budget4())//4+1
if __name__=='__main__':
 for line in open('sample160.log'):
  p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
  if B.lower()<8:continue
  print(B.N,B.K,B.H,B.branch,c,(B.budget4()+G.minimum(B.N))//4+1,pricing(B,G),flush=True)
