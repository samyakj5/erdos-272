"""Recompute the local prices used in polar9.py."""
import sys
from pathlib import Path
base=Path(__file__).resolve().parent
sys.path.insert(0,str(base))
from closure9 import check,patterns,shapes
from auditTail10 import audit
from inactive2 import cap
from math import comb
from corridor import sixty

if not __debug__:raise RuntimeError('Do not disable assertions.')
assert max(sum(patterns(U).values())for U in shapes(4))<=6
check(5);check(6)
assert max(cap(7,2))<=3
assert audit(7,2,30)>=30
assert audit(8,1,19)>=19
sixty.QT[9]=48
h,b=sixty.tablet(9)
assert h==[0,13,6,4,3,3,0] and b==[0,7,4,2,1,1,0]
print('9',h,b)
f,_=sixty.tablet(10)
assert all(sixty.loss(8,-a,0)<=f[a] for a in range(1,7))
for l in range(9,158):
    if sixty.S.shifted(l)>=35:continue
    for a in range(1,l-1):
        assert comb(l,2)-sixty.loss(l,-a,0)+(h[a]if a<=5 else 0)>=35
print('One-label comparisons passed.')

from lodge9 import light9,two
from itertools import combinations
for n in range(120,158):
    for t in range(1,4):
        assert all(two(n,t,7,8,j,9)<=light9(n,t)for j in range(1,6))
pairs=set()
for l in range(3,10):
    for row in combinations(range(9),l):
        if row[0]:continue
        if any(3<=j-i<=5 and (i>0 or j<row[-1])for i,j in combinations(row,2)):continue
        shifts=[[i for i in row if i+t in row] for t in [1,2]]
        assert any(shifts)
        if any(max(u)-min(u)>1 for u in shifts if u):continue
        if l>=4:pairs.add(row)
assert pairs=={(0,1,2,8),(0,6,7,8)}
n=157
count=0
for d in range(2,(n-1)//9+1):
    P=set(range(d,9*d,d));A=P|{0};B=P|{9*d}
    for e in range(d+1,(n-1)//9+1):
        if 9*d%e:continue
        for a in range(8-(9*d)//e):
            Q={(i-a)*e for i in range(8)}
            if P&Q:continue
            C=Q|{min(Q)-e};D=Q|{max(Q)+e}
            for t in range(2,(n-1)//10+1):
                if t==e or t==d:continue
                for r in range(max(C|D)-n+1,n+min(C|D)-10*t):
                    R={r+i*t for i in range(2,9)}
                    if len(R&P) in range(1,6) or len(R&Q) in range(1,6):continue
                    E=R|{r,r+t};F=R|{r+9*t,r+10*t}
                    count+=1
                    assert not all(X&Y for X in [A,B,C,D] for Y in [E,F])
print('Regular 9-members passed',count,'placements')
P={0,4,6,7,8,9,10,12,14}
V=[{x+i for x in T}for T in (P,{14-x for x in P}) for i in range(15)]
def good(Z):
    return bool(Z) and (len(Z)<=2 or (max(Z)-min(Z))==(len(Z)-1)*min(abs(x-y)for x,y in combinations(Z,2)))
edges={(i,j)for i,j in combinations(range(30),2)if good(V[i]&V[j])}
assert all(any(p not in edges for p in combinations(C,2))for C in combinations(range(30),5))
print('Mixed surcharge passed')
