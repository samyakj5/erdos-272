"""Possible AP4 and AP5 involving at most one x outside 3..5 given positions."""
from itertools import combinations,product
from math import gcd,lcm
from collections import Counter
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**i*x*det([row[:i]+row[i+1:]for row in M[1:]])for i,x in enumerate(M[0])if x)
def shapes(r):
    # d_i gaps, consecutive U positions. Each AP4 on >=3 U entails a relation
    # (x_j−x_i):(x_k−x_j) = 1:1, 1:2 or 2:1.
    triples=list(combinations(range(r),3))
    eqn=[tuple([0]*i+[b]*(j-i)+[-a]*(k-j)+[0]*(r-1-k))for i,j,k in triples for a,b in ((1,1),(1,2),(2,1))]
    out=set()
    for rows in combinations(eqn,r-2):
        d=tuple((-1)**j*det([t[:j]+t[j+1:]for t in rows])for j in range(r-1))
        if min(d)<0 and max(d)<0:d=tuple(-x for x in d)
        if min(d)<=0:continue
        g=gcd(*d);d=tuple(x//g for x in d)
        out.add(tuple(sum(d[:j])for j in range(r)))
    return out
def patterns(U):
    U=set(U);opts={}
    for x,y in combinations(sorted(U),2):
        d=y-x
        for L in (4,5):
            for i in range(L-1):
                w=frozenset(x+(j-i)*d for j in range(L))
                if len(w-U)<=1:
                    opts[w]=tuple(w-U)
    return Counter(b[0] if b else None for b in opts.values())
if __name__=='__main__':
 for r in (4,5):
    W=shapes(r)
    U={z:patterns(z)for z in W}
    print(r,len(W),Counter(sum(t.values())for t in U.values()))
    print(sorted(U.items(),key=lambda s:sum(s[1].values()),reverse=True)[:5])
