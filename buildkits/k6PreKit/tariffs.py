"""Independent small support and tariff check by weighted maximal clique recursion."""
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from small import ap,miss

pair=frozenset((0,12))
P=frozenset((-24,-12,-6,0,4,6,8,12,18,24,36))
E=frozenset({2*x-y for x in P for y in P}|{(x+y)//2 for x in P for y in P})-P
sets=[pair.union(t) for j in range(4) for t in combinations(sorted(P-pair),j)]
adj=[sum(1<<i for i,t in enumerate(sets) if s!=t and ap(t&s)) for s in sets]
values=[14-miss(s) for s in sets]
@cache
def vertices(D,s):
    return sum(1<<i for i,t in enumerate(sets) if len(t)>=s and t<=D)
def bits(v):
    while v:
        yield (v&-v).bit_length()-1
        v&=v-1
@cache
def omega(mask):
    # Any maximal clique contains either a pivot or at least one nonneighbour.
    if not mask: return 0,0
    if omega.cache_info().misses>100000: raise OverflowError('light diagnostic limit')
    a=b=0
    pivot=max(bits(mask),key=lambda i:(adj[i]&mask).bit_count())
    for i in bits(mask&~adj[pivot]):
        u,v=omega(mask&adj[i])
        a=max(a,1+u)
        b=max(b,values[i]+v)
        mask^=1<<i
    return a,b

def short(s):
    allowed={frozenset(p for p in P if a<=p<=b and (p*g)%12==0) for g in (1,2,3,6)
             for a in P if a<=0 for b in P if b>=12}
    return max(omega(vertices(D,s))[0]-len(D) for D in allowed)

@cache
def surcharge(D,s,u):
    w=14-comb(s-1,2)
    return max([0]+[14-w-miss(pair.union((u,),t)) for k in range(s-3,3) for t in combinations(D-pair,k)])

@cache
def tariff(D,s,extra):
    return omega(vertices(D,s))[1]-(14-comb(s-1,2))*len(D)+sum(surcharge(D,s,u) for u in extra)

def profiles(n):
    ans=set()
    for g in range(1,n):
        for x in range(n-g):
            X=frozenset(u for u in P|E if g*u%12==0 and 0<=12*x+g*u<12*n)
            ans.add((P&X,E&X))
    return ans

if __name__=='__main__':
    assert __debug__
    a=[short(s) for s in range(2,6)]
    print('unit intercepts',a,'clique states',omega.cache_info())
    assert a==[7,6,3,-2]
    b=[tuple(max(tariff(D,s,extra) for D,extra in ps) for s in (4,5)) for ps in map(profiles,range(31,54))]
    print('weighted intercepts',b)
    assert b==[(67,28)]*6+[(70,34)]*6+[(73,40)]*6+[(73,41)]*5
