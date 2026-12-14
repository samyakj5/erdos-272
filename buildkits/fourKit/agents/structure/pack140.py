"""Matching number of the three-point petals of four-term progressions."""
from functools import lru_cache

@lru_cache(60000)
def solve(F):
    if not F:return 0
    # Recursions are exact, so the order matters only for time.
    p=F[-1]
    return max(1+solve(tuple(x for x in F if not x&p)),solve(F[:-1]))

def group(d):
    for p in (2,3):
        while not d%p:d//=p
    return d

@lru_cache(6000)
def match(l,r,used,only=0,act=0,i=0):
    parts={}
    for y in range(1,max(l,r)+1):
        for d in (y,-y):
            if only*d<0:continue
            for T in ((d,2*d,3*d),)if only else ((d,2*d,3*d),(-d,d,2*d)):
                if any(x< -l or x>r or 0<x<=used for x in T):continue
                if act and not any(x%2 and abs(x-i)<act for x in T):continue
                k=group(y)
                parts.setdefault(k,[]).append(sum(1<<(2*abs(x)+(x>0))for x in T))
    return sum(solve(tuple(V))for V in parts.values())

@lru_cache(30000)
def up(l,r,used,o,act=0,i=0):
    return max(match(l+e,r+o-e,used,0,act,i)for e in range(o+1))
