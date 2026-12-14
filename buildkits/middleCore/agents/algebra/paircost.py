from math import sqrt
from functools import lru_cache
@lru_cache(None)
def divdata(N):
 pr=[[] for _ in range(N+1)];div=[[] for _ in range(N+1)]
 phi=list(range(N+1))
 for i in range(2,N+1):
    if not pr[i]:
        for j in range(i,N+1,i):
            pr[j].append(i);phi[j]-=phi[j]//i
    for j in range(i,N+1,i):div[j].append(i)
 return pr,div,phi
@lru_cache(None)
def compute(N,t,method=1):
 pr,div,phi=divdata(N)
 cost=[0]*(N+1)
 for g in range(2,N+1):
    ret=0
    for u in div[g]:
        a=sum(p<=pr[u][0] and (p<pr[u][0] or len(pr[u])>=2) for p in pr[g//u])
        pure=0
        for q in pr[u]:
            step=(g//u)*q
            k=min(2,(N-g)//step) if method&1 else 2
            mult=len(pr[step])
            pure+=k*(t-1/mult) if method&2 else k*t
        ret+=max(0,a*t+pure-phi[u] if method&4 else a*(t-1)+pure*(t-1)/t)
    cost[g]=ret
 return cost
def probe(n,k,t):
 for method in (0,1,5,7):
    c=compute(n-1,t,method)
    e=sorted(c,reverse=True)
    print(n,k,t,method,round(sum(c)/n**2,5),round(sum(e[i//2] for i in range(k))/n/k,5),e[:5])
if __name__=='__main__':
 for n,k,t in [(650,18,4),(1000,21,5),(2000,27,6),(3000,34,8)]:
    probe(n,k,t)
