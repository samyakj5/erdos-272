"""Small gap-payment diagnostic for the 11/12/13 pooling, without running the board engines."""
from pathlib import Path
import sys
from math import comb,gcd
from itertools import combinations
if not __debug__: raise RuntimeError
A=Path(__file__).resolve().parent/'independent/assembled150'
sys.path.insert(0,str(A/'structure'))
from charge13 import united,S
# Lists as printed in large-tables.tex. Index zero is a sentinel.
lists={
  11:(80,(0,22,10,7,4,4,3,3,0),(0,14,5,5,2,2,1,1,0)),
  12:(97,(0,21,15,6,5,3,2,2,1,0),(0,12,8,3,1,0,0,0,0,0)),
  13:(120,(0,35,16,8,7,5,4,4,3,3,0),(0,21,10,6,5,3,2,2,1,1,0))}
def spanned(*points):
    seq=sorted(points)
    x,y,z=seq
    return range(x,z+1,gcd(y-x,z-y))
def triples(L,y,z=None):
    points=tuple(range(1,L+1))+(y,)+(() if z is None else (z,))
    present=set(points)
    return sum(1 for a,b,c in combinations(points,3)
            if any(x==y or x==z for x in (a,b,c))
            and present.issuperset(spanned(a,b,c)))
for k,(q,H,T) in lists.items():
    assert tuple(map(tuple,united(k)))==(H,T),(k,united(k))
    l=k-2
    assert triples(l+1,1-l)==1
    for a in range(1,l-1):
        assert triples(l+1,-a)<=H[a]
    two=mixed=0
    for L in range(l,699):
        if 2*S.shifted(L)>=q:continue
        def fee(H,a):return H[a] if a<len(H) else 0
        for a in range(1,L-1):
            required=triples(L,-a)+1+q-L*L+(0 if L==l else L//2)
            assert required<=fee(T,a)<=fee(H,a)
            mixed+=1
            for b in range(a,2*L+1):
                for z in (-b,L+1+b):
                    if z==-a:continue
                    assert q-L*L+triples(L,-a,z)<=fee(H,a)+fee(H,b)
                    two+=1
    print('threshold',k,'rate',q,'mixed',mixed,'integral pairs',two)
assert lists[12][1][8:]==(1,0) and lists[12][2][8:]==(0,0)
_,H,T=lists[13]
for j in [11,12]:
    for x,y in zip(lists[j][1:],(H,T)):assert all(a<=b for a,b in zip(x,y))
assert H[1]>=max(22,19)+max(H[8],H[9]) and T[1]>=14+T[9]
print('Printed and computed gap lists and pooled tail inequalities agree.')
