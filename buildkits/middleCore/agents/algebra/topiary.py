"""Color the primitive exception list on the virtual board after ordinary exclusions."""
from functools import cache
from itertools import combinations
from math import gcd
import fabric2
@cache
def data8():return fabric2.bag(8,9)
@cache
def hulls(Q):
    S=set(Q)
    failed=set()
    for i,j,k in combinations(Q,3):
        u=gcd(j-i,k-i)
        if any(x not in S for x in range(i+u,k,u)):failed.add((i,k))
    return tuple((i,k)for i,k in failed if not any(i<=x and y<=k and (i,k)!=(x,y) for x,y in failed))
def eligible(n,g,S,a,q,u,v,z):
    for x in range(n-g*S[-1]):
        if not any(a-1-q<=x+g*t<=n-a+q for t in S):continue
        rem=[(x+g*i,x+g*j)for i,j in hulls(S) if u<=x+g*i and x+g*j<n-v]
        if rem:
            left=max(a-1,max(i+1 for i,_ in rem))
            right=min(n-a,min(j-1 for _,j in rem))
            if left>right:continue
            if any((i-u+1)*(n-v-j)>z for i,j in rem):continue
        yield x//g
def color(candidates):
    colors=[];price=0
    for weight,Q in sorted(candidates,reverse=True):
        for cls in colors:
            if not any(fabric2.prog(P&Q)for P in cls):
                cls.append(Q);break
        else:
            price+=weight; colors.append([Q])
    return price
def cost(n,g,a,q,u,v,z,C,dbg=False):
    candidates=[]
    for S,charge in C.items():
        if g*S[-1]>=n:continue
        if g*S[-1]<a-q and a*(a-g*S[-1])>z:continue
        mask=sum(1<<j for j in S)
        candidates.extend((charge,mask<<t)for t in set(eligible(n,g,S,a,q,u,v,z)))
    price=color(candidates)
    if dbg:print(n,g,a,q,u,v,z,len(candidates),price)
    return price
def bill(n,a,q,o,z,C,book,pieces=2,dbg=False):
    assert all(Q[-1]>=8 for Q in C)
    def once(u,v):
        return sum(min(book[min(len(book)-1,(n-1)//g+1)],cost(n,g,a,q,u,v,z,C,dbg))for g in range(1,n//8+1))
    return max(once((o*(i+1))//(2*pieces),o-(o*i)//(2*pieces))for i in range(pieces))
if __name__=='__main__':
    from figprice import BOOK,fee
    for n,a,q,o,z in ((101,40,13,12,345),(101,35,15,16,400),(101,34,16,20,500),(100,40,14,13,300)):
        ans=bill(n,a,q,o,z,data8(),BOOK[8],2,n==101 and a==40)
        print(n,a,q,o,z,ans,fee(n,8),flush=True)
