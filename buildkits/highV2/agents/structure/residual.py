"""Anchored clipped cost after peeling private positions."""
from math import gcd,lcm
from functools import cache
from itertools import combinations

@cache
def data(g,B):
    """Return possible pure steps, number of minimal holes, row bound."""
    from toll import groups
    admissible=tuple(e for e in range(1,B+1)if g%e==0)
    best={}
    for groups0,b,sz in groups(g):
        D=next(([v[0] for v in U]for h,U in groups0 if h==1),[])
        candidates=[e for e in admissible if g//e in D and g//e>1]
        for mask in range(1<<len(candidates)):
            steps=tuple(v for i,v in enumerate(candidates)if mask&(1<<i))
            allowance=0
            for e in steps:
                proper={lcm(e,j)for j in steps if e%j}
                total=2*min(len(proper)+b,sum(1 for d in range(2,g//e+1)if (g//e)%d==0))
                if not total:break
                allowance+=total
            else:
                r=allowance+b
                if r>=2:
                    prev=best.get((steps,b,sz),0)
                    best[steps,b,sz]=max(prev,r)
    return tuple((p,b,s,r)for (p,b,s),r in best.items())

@cache
def residual(n,h,g,t=2,dbg=False):
    # Row budget on an arbitrary subset of [n] of size m is m-loss.
    bound=h-t
    B=(n-1)//(h-t)
    best=None
    for p,b,s,r in data(g,B):
        union=max(h+(h+1)//3,2+s)
        if len(p)>=2:
            multiple=max(lcm(i,j)for i,j in combinations(p,2))
            union=max(union,2*h-1-(n-1)//multiple)
        if union-t*r<bound:
            bound=union-t*r
            best=p,b,s,r,union
    if dbg:print(g,bound,best)
    return bound

@cache
def discount(n,h,t=2):
    return min(residual(n,h,g,t)for g in range(1,n))

if __name__=='__main__':
    from roof119 import *
    for h in range(11,42):
        F=sorted((residual(80,h,g),g)for g in range(1,80))
        print(h, F[:5])
    for h in [24,26,28]:
        for g in [12,24,30,36,48,60,72]:residual(80,h,g,dbg=True)
