"""Offline local checks of the small rate table, nine-point exceptions and gap payments.

Use Python 3.11 or later with assertions enabled. All coordinates are exact.
The active and inactive label enumeration uses separate integer scales.
"""
from fractions import Fraction
from math import lcm, gcd, comb
from itertools import combinations
from functools import lru_cache
from collections import defaultdict, Counter

if not __debug__:
    raise RuntimeError("Assertions required")


def row(L,f,target):
    h=min(L,f+1)
    den=lcm(*range(1,L))*lcm(*range(1,h))
    P=frozenset(i*den for i in range(1,L+1))
    forbidden={0,(L+1)*den}
    def least(a,b,c):
        u=min(a,b,c);v=max(a,b,c);g=gcd(a-b,b-c)
        if v-u>=L*g:return None
        W=frozenset(range(u,v+1,g))
        if W&forbidden or len(W-P)>f:return None
        return W
    def candidates(x,y,lim):
        out=set()
        for gap in range(1,lim):
            assert (y-x)%gap==0
            d=(y-x)//gap
            for offset in range(lim-gap):
                out.update(x+d*(i-offset) for i in range(lim))
        return out-{x,y}
    def long(X):
        return any(all(i+(j-i)*t in X for t in range(2,L+1)) for i,j in combinations(sorted(X),2))
    def missing(a,b,c,Y):
        W=least(a,b,c)
        return W is None or len(Y|(W-P))>f
    core_claims=Counter()
    for a,b in combinations(P,2):
        for y in candidates(a,b,L)-P:
            W=least(a,b,y)
            if W:core_claims[W-P]+=1
    pool={frozenset()}
    for W in core_claims:
        pool.update({A|W for A in pool if len(W|A)<=f})
    @lru_cache(None)
    def forced_pairs(y):
        partial=defaultdict(list)
        for x in P:
            for z in candidates(y,x,h)-P:
                W=least(y,x,z)
                if W and W&P=={x}:partial[z].append(W-P)
        return partial
    records=set()
    trials=0
    for Y in pool:
        r=f-len(Y)
        price=f*comb(L,2)-sum(n for w,n in core_claims.items() if w<=Y)
        price+=sum(missing(a,b,c,Y) for a,b,c in combinations(Y,3))
        price+=sum(missing(a,b,c,Y) for a,b in combinations(Y,2) for c in P)
        # A pair at ranks i<j has j-i-1 intervening labels.
        # At most j-i+1 core terms can complete a spanned triple.
        price+=min(sum(max(0,L-(j-i+1)) for i,j in combinations(A,2)) for A in combinations(range(f),r))
        if price>=target or long(Y|P):continue
        price+=r*L*len(Y)
        good=Counter()
        if r:
            for y in Y:
                for z,Ws in forced_pairs(y).items():
                    if z not in Y:good[z]+=sum(len(W-Y)<=r for W in Ws)
            assert price-sum(sorted(good.values(),reverse=True)[:r-1])>=target,(L,f,Y)
        for Z in combinations([z for z in good if good[z]],r):
            if price-sum(good[z] for z in Z)>=target:continue
            X=Y.union(Z,P)
            if long(X):continue
            trials+=1
            value=sum(any(z not in X for z in range(a,c,gcd(b-a,c-b))) for a,b,c in combinations(sorted(X),3))
            if value>=target:continue
            labels=tuple(sorted(Fraction(x,den) for x in X-P))
            mirror=tuple(L+1-x for x in reversed(labels))
            records.add((value,min(labels,mirror)))
    print((L,f,target),"supports",len(pool),"exact trials",trials,"exceptional",len(records),"values",sorted(Counter(i for i,y in records).items()))
    if L+f==9 and f>=3:print("nine",[(v,tuple(map(str,Y))) for v,Y in sorted(records)])
    return records

def phi(j):
    return sum(gcd(i,j)==1 for i in range(1,j))
primes=[i for i in range(2,700) if phi(i)==i-1]
@lru_cache(None)
def shift(L):
    return comb(L,2)-sum(comb((L+p-1)//p,2)-(comb(L//(2*p),2) if p>2 else 0)
                         for p in primes if p<L)
def denominator(m,L):
    return sum(phi(j)*sum(range(m-j,0,-j)) for j in range(L,m))

def screen():
    # Enumerate all sizes, accumulating the denominator contribution at each L.
    tot = [0, 0] + [phi(j) for j in range(2, 700)]
    def A(m,j):
        a,b=divmod(m,j)
        return j*comb(a,2)+a*b
    need=set()
    for m in range(5,701):
        d=0
        for L in range(m-1,1,-1):
            d+=tot[L]*A(m,L)
            f=m-L
            target=((6,10,15,21,28) if f==1 else (7,14,21,32,42))[min(9,m)-5]
            v=max(d,f*shift(L))
            if (m,L) in {(8,4),(10,5)}:
                v=max(v,d+tot[L-1]*(A(m,L-1)-A(m,2)//(L-2)))
                assert v>=(32 if m==8 else 64)
            if v<target:
                need.add((L,f))
    expected={(L,1) for L in range(4,11)}
    expected.update((L,2) for L in range(3,9))
    expected.update((L,3) for L in range(4,8))
    expected.update({(5,4),(6,4)})
    assert need==expected,need^expected
    print("Residual shape list verified for sizes 5 through 700")


def local():
    screen()
    # The two m=9 checks use 48, which is stronger than 42.
    assert not row(5,4,48)
    nine=row(6,3,48)
    assert nine=={(44,(-5,-3,-1)),(47,(-4,-1,8)),
                  (44,tuple(map(Fraction,("1/2","3/2","5/2")))),
                  (47,(-1,Fraction(5,2),Fraction(7,2)))}
    for L,f,q in [(7,3,48),(6,4,68),(7,4,87),(8,4,108),(8,2,42)]:
        assert not row(L,f,q),(L,f,q)

def v(X):
    Y=set(X)
    covered=set()
    for a,b in combinations(sorted(Y),2):
        d=b-a
        if a-d in Y:continue
        A=[a,b]
        while A[-1]+d in Y:A.append(A[-1]+d)
        covered.update(combinations(A,3))
    return comb(len(Y),3)-len(covered)


def gaps():
    for m,L,limit in [(11,5,90),(11,4,110),(12,5,130)]:
        print('denominator',m,L,denominator(m,L))
        assert denominator(m,L)>=limit
    table=[
     (9,48,[13,6,4,3,3],[7,4,2,1,1]),
     (10,63,[14,7,5,4,3,3],[9,5,2,2,1,1]),
     (11,80,[22,10,7,4,4,3,3],[14,5,5,2,2,1,1]),
     (12,97,[21,15,6,5,3,2,2,1],[12,8,3,1]),
     (12,99,[22,16,7,5,4,4,3,3],[14,10,5,3,2,2,1,1]),
     (13,120,[35,16,8,7,5,4,4,3,3],[21,10,6,5,3,2,2,1,1])]
    for k,q,H,B in table:
        l=k-2
        assert H==sorted(H,reverse=True) and B==sorted(B,reverse=True)
        def get(A,i):return A[i-1] if i<=len(A) else 0
        for a in range(1,l):
            assert comb(l+1,2)-v([*range(1,l+2),-a])<=(1 if a==l-1 else get(H,a))
        lengths=[L for L in range(l,699) if 2*shift(L)<q]
        matching=[0,0,0]
        for L in lengths:
            for a in range(1,L-1):
                individual=comb(L,2)-v([*range(1,L+1),-a])
                mix=q-L*L+individual+1+(0 if L==l else L//2)
                assert mix<=get(B,a)<=get(H,a)
                matching[1]+=mix==get(B,a)>0
                for b in range(a,2*L+1):
                    for z in (-b,L+1+b):
                        if z==-a:continue
                        deficit=q-v([*range(1,L+1),-a,z])
                        assert deficit<=get(H,a)+get(H,b),(k,q,L,a,b,z,deficit)
                        matching[0]+=deficit==get(H,a)+get(H,b)>0
                        matching[2]+=1
                # Outside the long-joint-progression range, only one joint hit.
                assert q-L*L+individual+1<=get(H,a)
        assert (l+1)**2-2*((l+1)//2)-7>=q
        print('K q active_lengths tight_integral tight_mixed integral_tests',k,q,lengths,*matching)

if __name__ == "__main__":
    local()
    gaps()
    print("Local shape, exception and gap checks passed.")
