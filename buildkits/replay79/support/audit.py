"""Check both integer weights and all primitive rooted profiles for n=61."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from clip import *
if not __debug__:raise RuntimeError('Assertions required')
A,C=pattern_data(0)
D,H=pattern_data(1)
assert A==exceptions()[0]
assert C==H and [Counter(C.values())[i] for i in range(1,6)]==[2,12,44,100,154]
assert len(A)==58 and len(D)==144
for X,r in C.items():
    assert X==tuple(sorted(set(X))) and len(X)>=6 and X[0]<=0<=X[-1] and X[-1]-X[0]<=60 and 0 in X
    assert gcd(*X)==1 and not ap(set(X))
    off=set(X)-{0}
    assert all(any(not gap(set(X),y,z) for z in off-{y})for y in off)
    assert C[tuple(sorted(-x for x in X))]==r
assert max(clique(A)[0])==75
assert max(clique(D)[0])==140
v=lambda q:q*(119-q)//2-max(0,(q-1)//2)
assert all(v(i)<=v(i+1)for i in range(60))
for c in range(61):
    pairs=[(a,b)for a,b in combinations(set(range(-c,61-c))-{0},2)if not ap({0,a,b})]
    assert len(pairs)<=1740
print('Verified 61 roots, 312 primitive patterns, 58 and 144 positive weights. Maximum fees 75 and 140.')
