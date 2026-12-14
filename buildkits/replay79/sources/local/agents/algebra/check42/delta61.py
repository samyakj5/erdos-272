"""Two-sided mark allocation with an explicit exception table."""
from double61 import *
import double61
from bisect import bisect_right

@cache
def costs_in_arm(u,v,t):
    # Distances on the d-arm and on the D-arm from c inside I.
    out=[]
    for m in (2,3,4):
        if m>t:continue
        for d in range(1,min(u,v//m)+1):
            q=(u+1-d)*(v+1-m*d)
            out.append(q)
            if m==2 and t==4 and u>=4*d:out.append(q)
    return tuple(out)
@cache
def innertable(N,t):
    # Index by the number of uncovered pairs. For each permitted weight
    # q store the largest exception bound over the entire interval.
    stop=2+N*N//4
    row=[0]*stop
    for a in range(N//2+1):
        b=N-a
        charges=sorted(costs_in_arm(a,b,t)+costs_in_arm(b,a,t))
        for i,x in enumerate(charges,1):
            row[x]=max(row[x],i)
    for j in range(1,stop):
        row[j]=max(row[j],row[j-1])
    return tuple(row)
@cache
def exterior_prices(n,L):
    human=exterior(n,L)
    T=tuple(human[v]-v*((n-2)-max(n-v-1,n-L+2))for v in range(n))
    assert all(a<=b for a,b in zip(T,T[1:]))
    return T
@lru_cache(80000)
def allocation(n,L,v,z):
    # Upper envelope over the true number v' of exterior positions.
    T=exterior_prices(n,L)
    best=0
    for o in range(v,-1,-1):
        if T[o]+2*z<=best:break
        E=innertable(n-o-1,L-2)
        best=max(best,T[o]+z+min(z,E[min(z,len(E)-1)]))
    return best
@lru_cache(500000)
def sharpen(n,L,d,o,z):
    if d<=0 or o>=n:return INF
    if L not in (5,6):return doublemark(n,L,d,o,z)
    return max(allocation(n,L,o+s,z-d*s) for s in range(min(z//d,n-o-1)+1))//(L-2)
def install():
    for name in ('mark80','port80','track61','joint61','nearest61','strand80','silt61','tide61','bay61'):
        mod=sys.modules.get(name)
        if mod and getattr(mod,'marks',None) is doublemark:mod.marks=sharpen
    assert mark80.central_bounds.__globals__['marks'] is sharpen
    assert nearest61.joint.__globals__['marks'] is sharpen
install()
