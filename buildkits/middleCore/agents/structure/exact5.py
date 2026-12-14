"""All ten-point sets with a longest progression of size five have price >=80."""
from itertools import combinations
from collections import Counter
from math import gcd
from functools import cache
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from shape10 import shapes,patterns
D=12**6
P=frozenset(d*D for d in range(1,6))
def lines(W,idx):
    """Every length-idx progression with two points in W."""
    for a,b in combinations(sorted(W),2):
        for g in range(1,idx):
            assert (b-a)%g==0
            d=(b-a)//g
            for j in range(idx-g):
                yield frozenset(a+(i-j)*d for i in range(idx))

def count(W):
    v=[0,0,0,0]
    for a,b in combinations(sorted(W),2):
        d=b-a
        for i in range(2,6):
            if a+i*d not in W:break
            v[i-2]+=1
    return v

def trial():
    # any unfilled candidate yielding >= 11 long progressions must be checked.
    z=Counter();record=[]
    @cache
    def extend(W):
        z[len(W)]+=1
        m=len(W)
        a,b,c,h=count(W)
        if h:return
        r=10-m
        assert a+2*b+2*c<=40,(a,b,c,r,sorted(W))
        if r==0:return
        # Terminal when no further AP4,5 has two W and at least one new point.
        if r<=4:
            if r>=2:
                assert b+c+{2:0,3:2,4:6}[r]<=10,(r,a,b,c,sorted(W))
            elif b+c>=11:
                for T in set(lines(W,3)):
                    if not T<=W:extend(W|T)
        else:
            assert W==P
        # Other branches have a crossing AP4 or AP5.
        for t in (4,5):
            for T in set(lines(W,t)):
                if not T<=W and len(W|T)<=10:extend(W|T)

    # Full-rank five-point patterns with at least eight opportunities.
    q=0
    for U in shapes(5):
        ctr=patterns(U)
        if sum(ctr.values())<8:continue
        for y,z0 in combinations(sorted(i for i in ctr if i is not None),2):
            for i,j in combinations(range(1,6),2):
                B=set((z0-y)*v for v in range(1,6))
                B.update((v-y)*(j-i)+i*(z0-y)for v in U)
                if len(B)<10:continue
                a,b,c,h=count(B)
                assert h or a+2*b+2*c<=40,(B,a,b,c,h)
                q+=1
    print('five-pattern maps',q,flush=True)
    assert max(sum(patterns(U).values())for U in shapes(4))<=6
    extend(P)
    print('closures',z,flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    trial()
