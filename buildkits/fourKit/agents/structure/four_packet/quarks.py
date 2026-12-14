"""Generate the exceptional sets for 7 <= H <= 13 by direct board enumeration.

Use only finite progressions and integer arithmetic. Shapes with fewer than
q unspanned triples have a positive weight q-v. Dilations are separated
before bounding the total weight by a coloring of compatible translates.
"""
from functools import cache,lru_cache
from itertools import combinations
from math import gcd,comb
MAX={7:23,8:27,9:33,10:40,11:51,12:60,13:69}
def phi(j):return sum(gcd(i,j)==1 for i in range(1,j))
def bound(m,j):
    a,r=divmod(m,j)
    return comb(a,2)*j+r*a
def mask(H):return sum(1<<x for x in H)
@lru_cache(140000)
def grid(a,b,c):
    l,r=min(a,b,c),max(a,b,c)
    g=gcd(b-a,c-a)
    return range(l,r+1,g)
def private(X):
    Y=set(X)
    return sum(any(z not in Y for z in grid(a,b,c)) for a,b,c in combinations(X,3))
def isap(X):
    return len(X)<=2 or max(X)-min(X)==(len(X)-1)*gcd(*(x-min(X) for x in X))
def normalized(X):
    X=sorted(X);g=gcd(*(x-X[0] for x in X))
    return tuple((x-X[0])//g for x in X)
def shapes(n,H):
    q=comb(H-1,2);out={}
    for m in range(H,H+5):
      for L in range(2,m):
        tails=sum(phi(j)*bound(m,j) for j in range(L,m))
        f=m-L
        # Two distinct longest L-progressions meeting on more than ceil(L/2) terms
        # in common would have equal steps and form a longer progression.
        # If no complement can overlap another, count those complements.
        if 2*L-m+1>(L+1)//2:
            tails+=phi(L-1)*max(0,bound(m,L-1)-m//f)
        if tails>=q:continue
        for d in range(1,(n-1)//(L-1)+1):
            P=frozenset(range(0,L*d,d));end=max(P)
            tests=[]
            for y in range(end+1-n,n):
                if y in P or y in (-d,L*d):continue
                t=0
                for a,b in combinations(P,2):
                    G=grid(a,b,y)
                    t+=len(G)>L or -d in G or L*d in G or len(set(G)-P)>f
                tests.append((t,y))
            if sum(t for t,y in sorted(tests)[:f])>=q or len(tests)<f:continue
            assert m<H+4 and f<=3,(n,H,m,L,d)
            for batch in combinations(tests,f):
                if sum(t for t,y in batch)>=q:continue
                X=P.union(y for t,y in batch)
                if max(X)-min(X)>=n or isap(X):continue
                v=private(tuple(sorted(X)))
                if v>=q:continue
                Y=normalized(X)
                assert out.get(Y,q-v)==q-v
                out[Y]=q-v
    return out

@cache
def compatible(x):
    if not x:return False
    low=x&-x
    x^=low
    if not x:return True
    second=x&-x
    d=second.bit_length()-low.bit_length()
    while x:
        low<<=d
        if not x&low:return False
        x^=low
    return True

def bits(X):
    while X:
        m=X&-X;X-=m;yield m.bit_length()-1
def pack(F,exact=False):
    if not F:return (0,)
    # At fixed dilation, take a member starting at zero. Every other
    # member must meet it and therefore starts no later than its diameter.
    P=sorted(((mask(X),v,X[-1])for X,v in F.items()),reverse=True)
    L=max(w for A,v,w in P)
    cells=[(X<<s,v,s+w) for X,v,w in P for s in range(L+1)]
    @cache
    def graph(i):
        X=cells[i][0]
        return sum(1<<j for j,(Y,_,_)in enumerate(cells)
                   if i!=j and compatible(X&Y))
    @cache
    def greedy(M):
        colors=[];bound=0
        for i in sorted(bits(M),key=lambda j:cells[j][1],reverse=True):
            for k,row in enumerate(colors):
                if (row>>i)&1==0:
                    colors[k]=row|graph(i);break
            else:
                colors.append(graph(i));bound+=cells[i][1]
        return bound
    def descend(M,total,incumbent):
        if not M:return max(total,incumbent)
        while M and total+greedy(M)>incumbent:
            i=max(bits(M),key=lambda j:cells[j][1])
            M^=1<<i
            incumbent=descend(M&graph(i),total+cells[i][1],incumbent)
        return incumbent
    bounds=[0]
    for w in range(1,2*L+2):
        M=sum(1<<j for j,(_,_,z) in enumerate(cells)if z<w)
        best=bounds[-1]
        for i in range(0,len(cells),L+1):
            if cells[i][2]>=w:continue
            M^=1<<i
            if exact:best=descend(M&graph(i),cells[i][1],best)
            else:best=max(best,cells[i][1]+greedy(M&graph(i)))
        bounds.append(best)
    return tuple(bounds)
def price(n,tab):
    return sum(tab[min((n-1)//g+1,len(tab)-1)]for g in range(1,n))
@cache
def allowance(H):
    return pack(shapes(MAX[H],H))
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    for H,n in MAX.items():
        F=shapes(n,H)
        T=pack(F)
        print(H,n,len(F),max(map(len,F)),price(n,T),*T,flush=True)
