"""F2 independence of all possible zero-diagonal crooked rows in #272.

Default board size 18. The optional 19-point case needs a separate proof of
the same fourteen-consecutive-points exclusion before this can be applied.
"""
from math import comb,gcd
from collections import Counter
import sys
if not __debug__:
    raise RuntimeError('Enable assertions')
n=int(sys.argv[1]) if len(sys.argv)>1 else 18
assert n in (18,19)
def lo(x):return (x&-x).bit_length()-1
def hi(x):return x.bit_length()-1
def step(x):return lo(x&(x-1))-lo(x)
def reverse(x):return int(format(x,'0%db'%n)[::-1],2)
A=set()
for i in range(n):
    for d in range(1,n):
        x=0
        for j in range(i,n,d):
            x|=1<<j
            A.add(x)
diag=[0]*(1<<n)
for P in A:
    if P.bit_count() in (3,4,6):diag[P]=1
    if P.bit_count()>=14:diag[P]=1000
for p in range(n):
    bit=1<<p
    for x in range(1<<n):
        if x&bit:diag[x]+=diag[x^bit]
gap={x:comb(x.bit_count()-1,2)-c for x,c in enumerate(diag)
     if 0<c<1000 and x not in A and comb(x.bit_count()-1,2)<=c}
assert set(gap.values())=={0,-1}
Z=list(gap)
P=[a for a in A if 2<=a.bit_count()<14]
pairs=[a for a in P if a.bit_count()==2]
F={x:1|(x<<1)|sum((1<<(n+1+i)) for i,b in enumerate(pairs) if x&b==b) for x in P+Z}
def indep(L,x):
    base={}
    for a in L+[x]:
        v=F[a]
        while v:
            i=v.bit_length()-1
            if i not in base:
                base[i]=v
                break
            v^=base[i]
    return bool(v)
stats=Counter()
def test(x):
    maxL=10 if gap[x]<0 else 6
    L=[a for a in P if (x&a) in A and (x&a).bit_count()<=maxL]
    M=[a for a in Z if (x&a) in A and (x&a).bit_count()<=maxL]
    for p in range(n):
        for z in range(6):
            R=[a for a in L if lo(a)<=p<=hi(a) and (lo(a)-z)%gcd(step(a),6)==0]
            stats['frames']+=1
            if indep(R+M,x):continue
            stats['split']+=1
            assert indep([a for a in R if a.bit_count()>2]+M,x),(x,p,z)
            for u in R:
                if u.bit_count()==2:
                    stats['pairs']+=1
                    assert indep([a for a in R+M if a&u],x),(x,p,z,u)
if __name__=='__main__':
    print('Board',n,'small diagonal counts',sorted(Counter(gap.values()).items()))
    for x in Z:
        if x<=reverse(x):
            stats['rows']+=1
            test(x)
    print('Passed',sorted(stats.items()))
