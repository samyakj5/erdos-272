"""Recompute the support and the two zero increments in Proposition 8.3."""
from itertools import combinations, permutations
from math import comb, gcd
from pathlib import Path
import sys
if not __debug__: raise RuntimeError("assertions required")
sys.path.insert(0,str(Path(__file__).resolve().parent/'mid56/agents/algebra/check42'))
from turrets import prices, private, missing
P={0,2,4,6}
# A consecutive length-three subprogression through a label in a
# progression of length >=3 already contains two core points.
labels=({2*a-b for a,b in permutations(P,2)}|
        {(a+b)//2 for a,b in combinations(P,2)})-P
assert sorted(labels)==[-6,-4,-2,1,3,5,8,10,12]
def spanned(triple,row):
    a,b,c=sorted(triple)
    d=gcd(b-a,c-b)
    return set(range(a,c+1,d))<=row
def info(x,c):
    row=P|{x}
    lost=[s for s in combinations(row,3) if not spanned(s,row)]
    return len(lost),sum(c in s for s in lost)
for c in sorted(P):
    for x in range(-12,20):
        if x in P:continue
        v,m=info(x,c)
        assert v==private(tuple(sorted(P|{x})))
        assert m==len(list(missing({y-c for y in P|{x}})))
        assert (v<6)==(x in labels)
        if x not in labels:assert (v,m)==(6,3)
    for h in range(6,11):
        q=comb(h-1,2)
        def increase(x):
            v,m=info(x,c)
            return max(0,4*(q-v)-(q-10)*m-(q+6))
        assert increase(-8)==increase(14)==0
        for i,group in enumerate([labels,{x for x in labels if x%2==0},labels-{-2}]):
            new=prices(q)[c//2][i]
            old=sorted((increase(x) for x in group|{-8,14}),reverse=True)
            assert new+[0,0]==old
            assert all(sum(new[:r])==sum(old[:r]) for r in range(1,60))
print('PASS',sorted(labels),'All six triples are unspanned at -8 and 14. All reserve sums agree.')
