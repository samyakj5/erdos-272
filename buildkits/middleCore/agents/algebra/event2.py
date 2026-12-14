from paircost import divdata,compute
from functools import lru_cache
from itertools import accumulate
from math import sqrt
@lru_cache(None)
def event(n,K,t):
 N=n-1
 pr,div,phi=divdata(N)
 excess=compute(N,2*t,7)
 cost=[0]*(N+1)
 for g in range(2,N+1):
    nonpure=0; pure=0
    for m in div[g]:
        if len(pr[m])>=2:
            nonpure+=min(t,t*(K-1)/(m-phi[m]))
        qmax={p:0 for p in pr[m]}
        h=g//m
        room=min(2,(N-g)//m)
        if room:
            for r in div[m]:
                u=h*r
                w=min(t,t*(K-1)/(u+1),max(0,t-.5*(K-1-(N//(g//u)))))
                if w:
                    part=w/len(pr[r])
                    for p in pr[r]:qmax[p]=max(qmax[p],part)
            pure+=room*sum(qmax.values())
    cost[g]=max(pure,min(nonpure+pure,excess[g]/2))
 return cost
def profile(n,K,t,dbg=False):
 c=event(n,K,t)
 acc=list(accumulate(c))
 vals=[a+b for a,b in zip(acc,reversed(acc))]
 peak=max(vals); mean=sum(vals)/n
 q=sqrt(sum(a*a for a in vals)/n)
 if dbg:
    naive=sum(compute(n-1,2,0))*t
    slightly=sum(compute(n-1,2,1))*t
    print(n,K,t,*[round(a/n**2,5) for a in [naive,slightly,peak,q,mean]])
 return peak,q,mean
if __name__=='__main__':
 for n,K,t in [(650,18,4),(1000,21,5),(1500,25,5),(2000,27,6),(3000,34,8)]:
    profile(n,K,t,True)
