"""Check the v<16 prefix table by mandatory small subconfigurations and totients."""
from itertools import combinations
from math import gcd,comb
from collections import Counter

N=53
board=frozenset(range(N))
phi=[sum(gcd(i,j)==1 for i in range(1,j)) for j in range(9)]
def count(s):
    # A progression of q gaps accounts for phi(q) spanned triples.
    m=len(s)
    longest=2
    spanned=0
    for x,y in combinations(sorted(s),2):
        d=y-x
        z=y+d
        q=1
        while z in s:
            q+=1
            spanned+=phi[q]
            z+=d
        if q+1>longest:longest=q+1
    return comb(m,3)-spanned,m-longest
def candidates(m):
    # At m=6 we need either AP4, or >=5 AP3. Five triples use 15 pairs.
    # If all were distinct, each point has 5 pairs used in groups of two,
    # impossible. Two AP3 on a common pair give one of the following shapes.
    forms={6:((0,1,2,3),(0,1,2,4),(0,2,3,4)),7:(tuple(range(5)),),8:(tuple(range(6)),),9:(tuple(range(8)),)}[m]
    seen=set()
    for f in forms:
        for d in range(1,(N-1)//max(f)+1):
            for x in range(N-max(f)*d):
                t=frozenset({0}|{x+d*i for i in f})
                for H in combinations(board-t,m-len(t)):
                    S=t.union(H)
                    if S not in seen:
                        seen.add(S)
                        yield S

def table(m):
    full=bad=primitive=maxdef=tried=0
    for s in candidates(m):
        tried+=1
        v,b=count(s)
        if v<16:
            full+=1
            if b>0:
                loss=(10 if b==1 else 16)-v
                if loss>0:
                    maxdef=max(maxdef,loss)
                    bad+=1
                    primitive+=gcd(*s)==1
    print(m,'tested',tried,'prefixes',full,'exceptions',bad,'primitive',primitive,'max deficit',maxdef)
    assert maxdef<=6
    return full,bad,primitive

if __name__=='__main__':
    assert __debug__
    got=[table(m) for m in range(6,10)]
    assert got==[(8328,7468,5479),(725,18,3),(19,0,0),(6,0,0)]
