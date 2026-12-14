"""Both endpoints of each interior gap can be paid by one unspanned pair."""
from bay61 import *
import bay61,mark80,port80,sys
@cache
def exterior(n,L):
    t=L-2
    before=[0]
    for g in range(1,n):
        fee=2*sum(gcd(j,g//d)>1 for d in range(1,g+1)if g%d==0 for j in range(2,t+1))
        before.append(before[-1]+fee+n-2)
    out=[]
    for o in range(n):
        z=0
        for c in range(n):
            for a in range(max(0,o-(n-1-c)),min(c,o)+1):
                z=max(z,before[c]+before[n-1-c]-before[c-a]-before[n-1-c-o+a])
        out.append(z)
    assert all(a<=b for a,b in zip(out,out[1:]))
    return tuple(out)
@lru_cache(500000)
def doublemark(n,L,d,o,z):
    if d<=0 or o>=n:return INF
    T=exterior(n,L)
    return max(T[o+s]+2*(z-d*s) for s in range(min(z//d,n-o-1)+1))//(L-2)
def install():
    f=mark80.marks
    for name in ('mark80','port80','track61','joint61','nearest61','strand80','silt61','tide61','bay61'):
        mod=sys.modules.get(name)
        if mod and getattr(mod,'marks',None) is f:mod.marks=doublemark
    assert mark80.central_bounds.__globals__['marks'] is doublemark
    assert nearest61.joint.__globals__['marks'] is doublemark
install()
