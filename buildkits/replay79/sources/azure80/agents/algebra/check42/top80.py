from potential80 import *
@lru_cache(400000)
def fair(n,K,t,gaps):
    opts=[(m,g,w)for m,g,w in items(n,K,t) if gaps>>g&1]
    good=[]
    def pick(i,s,x):
        if x:good.append(tuple(x))
        for j in range(i,len(opts)):
            m,g,w=opts[j]
            if not s&m:pick(j+1,s|m,x+[(g,w)])
    pick(0,0,[])
    return good
def balance(n,K,t,k,o,z,a,b,amount,iters=12):
    d=n-1;m=n-K+t-(2*k-3)
    l,r=arms(n,K,t,m,o,z,a)
    start=o-b
    scale=256
    V=[0]*(n*n)
    for g in gaps(n,K,t):
        for x in range(n-g):V[x*n+x+g]=scale*(d-x)//(d+g)
    rows=[]
    for x in range(n):
        right=[tuple((x*n+x+g,w)for g,w in mask)for mask in fair(n,K,t,r[start+x]&((2<<(d-x))-1))]
        left=[tuple(((x-g)*n+x,w)for g,w in mask)for mask in fair(n,K,t,l[start+x]&((2<<x)-1))]
        rows.append((right,left))
    best=INF
    for it in range(iters):
        val=[]
        for right,left in rows:
            u=max(((sum(V[e]*w for e,w in mask),mask) for mask in right),default=(0,()))
            v=max(((sum((scale-V[e])*w for e,w in mask),mask) for mask in left),default=(0,()))
            val.append((u[0]+v[0],u[1],v[1]))
        val.sort(reverse=True)
        best=min(best,sum(a for a,b,c in val[:amount]))
        step=max(1,scale//(6+it))
        for a,r,l in val[:amount]:
            for e,w in r:V[e]=max(0,V[e]-step)
            for e,w in l:V[e]=min(scale,V[e]+step)
    return best//scale
if __name__=='__main__':
 for a,o,z in [(24,11,80),(21,11,110),(24,11,114)]:
    print(a,o,z,[balance(61,7,2,6,o,z,a,b,10)for b in range(o+1)])
