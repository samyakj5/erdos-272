from math import gcd
from collections import Counter
from functools import cache
from itertools import combinations
from pathlib import Path
from stats import ap
from rooted import gap, exceptions

def fee(X,y,rho):
    U=X-{0}
    yr=sum(gap(X,x,y)for x in U-{y})
    s=2-int(any(ap(X-{x})for x in U-{y}))
    return 4+rho*(3*s-2-max(s,yr))

def pattern_data(rho,ybest=True):
    T={}
    C={}
    for line in Path(__file__).with_name('connected.txt').read_text().splitlines():
        pat=tuple(map(int,line.split()))
        X=set(pat)
        U=X-{0}
        missing=[(x,y)for x,y in combinations(U,2)if gap(X,x,y)]
        r=len(missing)
        assert 1<=r<=5
        C[pat]=r
        if ybest:w=max(fee(X,y,rho) for y in U)-r
        else:w=max(4,4+2*rho)-r
        if w>0:T[pat]=w
    return T,C

def clique(data,N=60):
    pats=sorted(data,key=data.get,reverse=True)
    weights=[data[x] for x in pats]
    S=[set(X)for X in pats]
    graph=[sum(1<<j for j,y in enumerate(S)if i!=j and ap(x&y)) for i,x in enumerate(S)]
    @cache
    def best(mask):
        if not mask:return 0
        p=mask&-mask
        i=p.bit_length()-1
        return max(best(mask-p),weights[i]+best(mask&graph[i]))
    @cache
    def score(l,r):
        return best(sum(1<<i for i,X in enumerate(pats)if -l<=min(X) and max(X)<=r))
    M=[sum(score(c//g,(N-c)//g)for g in range(1,N+1))for c in range(N+1)]
    print('clique',len(pats),best.cache_info(),max(M),M[:31],flush=True)
    return M,best

if __name__=='__main__':
    A,C=pattern_data(0)
    assert A==exceptions()[0]
    print(len(A),len(C),Counter(C.values()),Counter(map(len,C)))
    print('max ext',max(max(X)for X in C))
    for i in [0,0.5,1]:
        D,C=pattern_data(i)
        print(i,len(D),Counter(D.values()))
        M,b=clique(D)
