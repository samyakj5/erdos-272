"""Number of ordered cross-pairs with a chain of possible intersection steps."""
from functools import cache
from math import gcd
@cache
def chain(g,blocks):
    steps=[u for u in range(1,g+1) if g%u==0 and all(b%u for b in blocks)]
    return all(v%u==0 for u in steps for v in steps if u<v)
def count(X,Y):
    f=0
    first={0}
    for x in sorted(X,key=lambda y:(abs(y),y)):
        earlier=first.copy()
        for y in sorted(Y,key=lambda z:(abs(z-x),z)):
            g=abs(y-x)
            f+=chain(g,frozenset(gcd(g,x-b)for b in earlier if min(x,y)<b<max(x,y)))
            earlier.add(y)
        first.add(x)
    return f
def audit(n=119):
    V=[{(j-i)*d for j in range(8)if i!=j}for d in range(1,(n-1)//7+1)for i in range(8)]
    costs=[]
    for i,X in enumerate(V):
        for Y in V[:i]:
            if X&Y or max(X|Y)-min(X|Y)>=n:continue
            costs.append(max(count(X,Y),count(Y,X)))
    assert min(costs)>=26
    print('8-term cross-pairs',len(costs),'minimum',min(costs))
if __name__=='__main__':
    if not __debug__:raise RuntimeError
    audit()
