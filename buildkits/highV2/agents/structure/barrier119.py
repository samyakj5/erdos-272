from group119 import *
from math import gcd
@cache
def exact(l,r,g,k):
    if r<g or l+r+1<k:return ()
    parts=[]
    if not g or not l:
        parts.append((max(0,l-k+2)+max(0,r-max(k-1,g)+1),pure(l)+pure(r)))
    if l and r:
        seats=sum(max(0,r-max(g,k-a-1)+1)for a in range(l+1))
        holes=sum(gcd(a,b)==1 for a in range(1,min(l,k-3)+1)
                  for b in range(max(1,g),min(r,k-2-a)+1))
        if g<=1:holes-=k-3
        parts.append((seats,both(l,r)-holes))
    return tuple(parts)
@cache
def top(w,u,g,k):
    if w<max(g,k-1):return 0
    return max(top(w-1,u,g,k),max((u*a-100*b for r in range(g,w+1)
                    for a,b in exact(w-r,r,g,k)),default=0))
@cache
def divisors(n):
    return [[d for d in range(2,(n-1)//2+1)if not g%d]for g in range(1,n)]
@cache
def expense(n,h,u,p,k):
    N=n-1;t=N//(h-1)
    def charge(d,b):
        w=N//d
        g=(p+d-1)//d
        if b==3:v=forced(w,g,u) if g else tables[u][w][0]
        else:v=top(w,u,g,b)
        if w>=h and p:v=max(v,min(tables[u][w][h-9],v+u*medium.f(h,w)))
        return v
    E=0;diff=[0,0];fee=[0,0]
    for d in range(2,N//2+1):
        w=N//d
        v=charge(d,k)
        E+=v
        fee.append(max(0,charge(d,3)-v))
        if d<=t:diff.append(u*medium.f(h,w+1)-v)
    return E+max(z+sum(diff[d]for d in J)for z,J in lists(n,t))+max(sum(fee[d]for d in S)for S in divisors(n))
@cache
def forcase(n,h,p,k):
    N=n-1;X=comb(N-h,2)
    def extra(u):
        cost=expense(n,h,u,p,k)
        if p==0:cost=max(cost,expense(n,h,u,1,k))
        return min(cost,stagecost(n,h,u,p))
    return [(u,(u-100)*X-extra(u)) for u in tables]
@cache
def better(n,h,d,D,mode,k):
    N=n-1
    low=m(n)-D;high=m(n)-d
    def option(p):
        F=reserve(n,p)[low]
        return max(((x-(u-100)*high-100*F+u-1)//u,u)for u,x in forcase(n,h,p,k))
    vals=[option(p)for p in (stages[:1] if mode==0 else stages[1:])]
    return n+N//4-1+min(x for x,u in vals)
if __name__=='__main__':
    for n,h,D in [(80,19,755),(80,22,1056),(80,14,392),(80,11,280),(90,16,632)]:
        print(n,h,D,lower(n,h))
        for mode in (0,1):
            print(mode,stronger(n,h,D-6,D,mode),[better(n,h,D-6,D,mode,k)for k in range(3,7)])
