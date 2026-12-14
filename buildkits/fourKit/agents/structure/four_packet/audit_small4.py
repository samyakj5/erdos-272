"""Independent small-domain validation of the registration and shape methods.

This is a cross-check, not a replacement for the large-board proofs or their
replay. No source or receipt in the private packet is changed by this script.
"""
from pathlib import Path
import sys
from itertools import combinations
from math import gcd,comb
from fractions import Fraction
from functools import cache
from collections import Counter

if not __debug__:raise RuntimeError('enable assertions')
sys.path.insert(0,str(Path(__file__).resolve().parent))
import quarks,upper,weighted,odd_extra
def code(seq):
    return sum(1<<x for x in seq)
def aps(n):
    return {code(range(i,j+1,d))
            for i in range(n)for j in range(i+1,n)for d in range(1,j-i+1)if (j-i)%d==0}|{1<<i for i in range(n)}
def close(f,n):
    for i in range(n):
        k=1<<i
        for m in range(k,1<<n,2*k):
            for z in range(m,m+k):f[z]|=f[z-k]
def triples(n):
    """Index all triples for all sets via subset sums, not a gcd hull test."""
    t=[0]*(1<<n)
    for i,T in enumerate(combinations(range(n),3)):t[code(T)]=1<<i
    close(t,n)
    good=aps(n)
    a=[0]*(1<<n)
    for m in good:a[m]=t[m]
    close(a,n)
    return good,t,[x^y for x,y in zip(t,a)]
def shapes(n):
    good,t,v=triples(n)
    incident=[t[-1]^t[(1<<n)-1-(1<<x)]for x in range(n)]
    expect={h:{}for h in range(5,14)}
    rootlist=Counter();stats=Counter()
    for b in range(1,1<<n):
        if b&1==0:continue
        X=tuple(i for i in range(n)if b>>i&1);m=len(X)
        ap=b in good
        assert quarks.isap(X)==quarks.compatible(b)==ap
        stats['total']+=1
        if m<3:continue
        V=v[b].bit_count()
        assert quarks.private(X)==V
        assert bool(V)!=ap
        if ap:continue
        stats['crooked']+=1
        g=gcd(*X)
        Y=tuple(x//g for x in X)
        for h in range(5,min(m,13)+1):
            if V<comb(h-1,2):expect[h][Y]=comb(h-1,2)-V
        for c in X:
            stats['roots']+=1
            R=(v[b]&incident[c]).bit_count()
            Z=tuple((x-c)//g for x in X)
            assert sum(1 for k in upper.missing(set(Z)))==R
            assert R>0
            if m>=10:assert R>=2
            if m>=11:assert R>=3
            for limit in (1,2,3):
                if m<=limit+2 or R>limit:continue
                if limit==3 and m>=10:continue
                if limit<=2 and m>=11:continue
                assert Z in upper.shapes(m,limit),(Z,R,m,limit)
                rootlist[m,limit]+=1
            # Singleton weighted prices. Every unpaid five-or-longer row
            # is covered by the rooted list or a V<6 length-five exception.
            if m>=5 and R>=3 and V<6:
                assert Y in expect[5]
                stats['singleton unrooted']+=1
    for H,F in expect.items():
        got=quarks.shapes(n,H)
        assert got==F,(H,len(F),len(got),sorted(set(F)^set(got))[:4])
    # Directly recover the lists of two unspanned pairs belonging to a fixed
    # uncovered quadruple with exactly one AP triple through the anchor.
    nr=0;entries=0
    for c in range(n):
        rows=set()
        for u in combinations([i for i in range(n) if i!=c],3):
            b=code(u)|1<<c
            if v[b].bit_count()!=3 or (v[b]&incident[c]).bit_count()!=2:continue
            pairs=tuple(e for e in combinations(u,2) if code(e)|1<<c not in good)
            assert len(pairs)==2
            rows.add((pairs,(u[0],u[-1])))
        got={(tuple(sorted(((x,y),(w,z)))),(l,r))for(x,y,w,z),(l,r)in upper.graph(n,c)}
        assert got==rows
        nr+=len(rows)
        for p in range(n):
            T,D=upper.extra(n,c,p,1)
            by={}
            for pairs,(l,r)in rows:
                if min(l,c)<=p<=max(r,c):
                    for e in pairs:by.setdefault(e,[]).extend([l,r])
            assert len(by)==T
            assert Counter((min(w),max(w))for w in by.values())==Counter(
                {(l,r):D[l][r]for l in range(n)for r in range(n)if D[l][r]})
            entries+=T
    print('SUBSETS',n,dict(stats),'root_hypotheses',sum(rootlist.values()),
          'shapes',[len(F)for F in expect.values()],'quadruples',nr,'slots',entries)

def span(u):return sum(2*i!=u for i in range(1,u))
def coeff(n,p):
    return max((Fraction(span(u),sum(span(p*u-i-j)for i in range(p)for j in range(p)))
                for u in range(3,(n-1)//p+1)),default=Fraction())
def rates():
    for n in range(5,70):
        r=sum(coeff(n,p)for p in upper.PRIMES)
        assert upper.alpha(n)==r and 0<=r<1
        # Compare the exact 2,3 overlap row by row with individually
        # enumerated middle terms on the two contributing prime lines.
        s=1-r+coeff(n,2)+coeff(n,3)
        for q in range(6):
            den,W=odd_extra.primary(n,q%2,q%3)
            for l in range(n):
                for h in range(l+1,n):
                    remove=sum(any((l-q)%p==(m-q)%p==(h-q)%p==0
                                   for p in (2,3))and 2*m!=l+h for m in range(l+1,h))
                    assert W[l][h-l-1]==6*den*(s*span(h-l)-remove)
        odd_extra.primary.cache_clear()
    for n in range(52,70):
        groups=[(1,(2,3,6)),(8,(4,8,12,16)),(3,(9,18)),(5,(5,10,15)),
                (7,(7,14,21)),(10,(20,)),(11,(11,22)),(13,(13,)),(17,(17,)),(19,(19,))]
        assert set(range(2,1+(n-1)//3))<=set(d for _,L in groups for d in L)
        assert all(6*w%d==0 for w,L in groups for d in L)
    print('PRIME overlap tables 5..69; CRT lifts checked through 69')
@cache
def layouts(n):
    cells=tuple((i,j)for i in range(n)for j in range(i+3,n))
    states={0}
    for a,b in cells:
        inside=code(k for k,(x,y)in enumerate(cells)if a<=x<=y<=b)
        states|={row|inside for row in states}
    assert len(states)==comb(2*(n-2),n-2)//(n-1),(n,len(states))
    return cells,tuple(tuple(i for i in range(len(cells))if row>>i&1)for row in states)
@cache
def primitive(b,c):
    cells=layouts(b)[0];good=aps(b)
    def v(l,r):
        total=0
        for x in range(l+1,r):
            if x+x==l+r or c not in(l,x,r):continue
            t=code((l,x,r));full=code(range(l,r+1))
            if not any((a&t)==t and (a&~full)==0 and a!=full for a in good):total+=1
        return total
    out=tuple(v(l,r)for l,r in cells)
    assert out==tuple(upper.pairs(l,r,c)for l,r in cells)
    return out
def direct(n,money):
    return max(sum(money[i]for i in state)for state in layouts(n)[1])
def boards():
    num=0;tested=0
    for b in range(4,11):
        cells,states=layouts(b)
        for c in range(-1,b):
            base=primitive(b,c)
            for P in range(b):
                for Q in range(P,min(b,P+2)):
                    H=5+(b+c+P)%4;q=comb(H-1,2);t=2*(q-3)
                    rate=1-upper.alpha(3*b)if P%2 else Fraction(1)
                    den=rate.denominator
                    trial=tuple(
                       den*(6*q*int(l<=P and r>=Q and (r-l+1>=H or l<=c<=r))
                            -t*base[i])-6*rate.numerator*span(r-l)
                       for i,(l,r) in enumerate(cells))
                    want=direct(b,trial)//den
                    assert upper.board(b,H,q,t,c,rate,P,Q)==want
                    num+=1;tested+=len(states)
        for c in range(b):
            for p in range(b):
                H=6;q=comb(H-1,2)
                D=(2*c+p)%12;V=(p+3*c)%7
                x=(c+p)%6
                rate=1-sum(coeff(b,d)for d in upper.PRIMES if d>=5)
                den=rate.denominator
                money=[]
                for i,(l,r) in enumerate(cells):
                    amt=6*q*int(l<=p<=r and (r-l+1>=H or l<=c<=r))
                    deduct=primitive(b,c)[i]*D
                    discarded=sum(2*v!=l+r and any((l-x)%d==(v-x)%d==(r-x)%d==0 for d in (2,3))
                                 for v in range(l+1,r))
                    money.append((amt-deduct+V*discarded)*den-rate.numerator*V*span(r-l))
                assert direct(b,money)//den==weighted.grid(b,c,p,H,q,D,V,1,0,x%2,x%3)
                num+=1;tested+=len(states)
    print('MARKINGS',num,'grid parameters',tested,'ideal scores')
if __name__=='__main__':
    shapes(15)
    boards()
    rates()
