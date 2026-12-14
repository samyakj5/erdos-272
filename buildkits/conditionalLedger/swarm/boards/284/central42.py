"""Central pivot of board 42 at k=6, h=7. Integer arithmetic only.

Run alongside penthouse5.py, passing the six-column shape file from
rank/shape_check.cpp with --shapes. In the review tree
the default import and input paths are inferred automatically.
"""
from collections import Counter, defaultdict
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import sys

here = Path(__file__).resolve().parent
location = here if (here/'penthouse5.py').exists() else here.parents[2]/'check33/mid56/agents/algebra/check42'
sys.path.insert(0, str(location))
import penthouse5 as P

N, H, Q, T, pivot = 42, 7, 21, 11, 20
R = (3*Q+6)*(N+7)+20*(Q-6)
assert 2*pivot+2 == N and T == Q-10 and R == 3681

def unspanned(Y):
    V = set(Y)
    for x, y, z in combinations(sorted(V), 3):
        if set(range(x, z+1, gcd(y-x, z-x)))-V:
            yield x, y, z

def ap(mask):
    if mask == 0:
        return True
    mask >>= (mask & -mask).bit_length()-1
    if mask == 1:
        return True
    step = ((mask-1) & -(mask-1)).bit_length()-1
    return not ((mask-1) & ~(mask << step))

def rooted_list():
    all_shapes = set(P.shapes(6, 3))
    for Y in P.six():
        for c in Y:
            all_shapes.add(tuple(y-c for y in Y))
    out = []
    for Y in all_shapes:
        triples = list(unspanned(Y))
        w = 4*(Q-len(triples))-T*sum(0 in t for t in triples)
        if w > 0:
            out.append((Y, w))
    return out

def rooted(c, forms):
    # Retain exactly the rooted placements spanning the pivot at each scale.
    total = 0
    for g in range(1, N):
        w = {sum(1 << (c+x*g) for x in Y): fee for Y,fee in forms
             if 0 <= c+Y[0]*g <= pivot <= c+Y[-1]*g < N}
        if not w:
            continue
        @cache
        def best(U):
            if not U:
                return 0
            x, others = U[0], U[1:]
            return max(w[x]+best(tuple(y for y in others if ap(x & y))), best(others))
        total += best(tuple(sorted(w)))
        best.cache_clear()
    return total

def candidates(file):
    # Same shape list as in the rank calculation. Include every translate
    # of size at least seven spanning the pivot.
    raw = file.read_bytes()
    assert sha256(raw).hexdigest() == 'e4da6b29e6cd5939e08608e75b1c5b5c5398bcee9c12170d6dc08bb8663c7717'
    out = []
    for line in raw.splitlines():
        m,k,v,one,g,split = map(int,line.split())
        if k < 7 or m.bit_length() > N:
            continue
        Y = tuple(i for i in range(N) if (m>>i)&1)
        assert len(Y) == k and len(list(unspanned(Y))) == v and 0 < v < Q
        # The key orders ties in the greedy coloring only.
        d, x, w = 99, 0, 0
        if k == 7 and one:
            for x in Y:
                core = [i for i in Y if i != x]
                d = core[1]-core[0]
                if all(b-a == d for a,b in zip(core,core[1:])):
                    w = core[0]
                    break
            else:
                raise AssertionError(Y)
        for a in range(max(0,pivot+1-m.bit_length()),min(1+pivot,N+1-m.bit_length())):
            out.append((v,d,(x+a)%d,x+a,w+a,m<<a))
    assert len(out) == len({x[-1] for x in out}) == 6967
    return sorted(out)

def incidence(M):
    at = [0]*N
    for i,row in enumerate(M):
        mask = row[-1]
        while mask:
            bit = mask & -mask
            mask -= bit
            at[bit.bit_length()-1] |= 1<<i
    return at

def nonneighbors(M, at):
    # Parallel AP tests. For the intersection prefix of a second row
    # with X, (next term, last term) records its obligatory extension.
    # The first hit has no obligatory extension yet. Skipping the next
    # term is allowed but then every later hit is rejected.
    result = []
    full = (1<<len(M))-1
    for i,row in enumerate(M):
        states = {(None,None): full}
        for y in range(N):
            if not ((row[-1]>>y)&1):
                continue
            new = {}
            for (a,b),U in states.items():
                left = U & ~at[y]
                if left:
                    new[a,b] = left
                if a is not None and y != a:
                    continue
                hit = U & at[y]
                if hit:
                    key = (None,y) if b is None else (2*y-b,y)
                    new[key] = new.get(key,0) | hit
            states = new
        mask = full ^ (1<<i)
        for key,U in states.items():
            if key != (None,None):
                mask &= ~U
        result.append(mask)
    return result

def supports(c,d,length):
    # Both orientations are obtained as d runs over all other points.
    for gap in range(1,length):
        if (d-c)%gap:
            continue
        step = (d-c)//gap
        for start in range(length-gap):
            Y = frozenset(c+(i-start)*step for i in range(length))
            if min(Y)>=0 and max(Y)<N:
                yield Y

def reserves(c,d):
    # Compute upper bounds when some high exceptional row avoids all of
    # G2 or all of G3. G4 contains every intersection of two short rows.
    pair = frozenset({c,d})
    H3 = list(supports(c,d,3))
    H = H3+list(supports(c,d,4))
    G3 = pair.union(*H3)
    G4 = pair.union(*H)
    outside = set(range(N))-G4
    inside = {}
    single = {x:[] for x in outside}
    for k in range(4):
        for subset in combinations(G4-pair,k):
            A = pair.union(subset)
            anchors = frozenset().union(*(Y for Y in H if Y<=A))
            for z in (outside|{None}) if k<3 else [None]:
                X = A if z is None else A|{z}
                if not min(X)<=pivot<=max(X):
                    continue
                bad = list(unspanned(X))
                w = max(0,4*(Q-len(bad))-T*sum(c in row for row in bad))
                if z is None:
                    inside[X] = w
                else:
                    single[z].append((w,anchors))
    # Any regular short row with two exterior positions has size five.
    multiple = {z:69 for z in outside}
    for X in supports(c,d,5):
        if min(X)<=pivot<=max(X) and len(X-G4)>=2:
            for z in X-G4:
                multiple[z] = 84
    @cache
    def best(V):
        if not V:
            return 0
        A,others = V[0],V[1:]
        return max(best(others),inside[A]+best(tuple(B for B in others if ap(sum(1<<x for x in A&B)))))
    def for_avoider(U):
        total = best(tuple(X for X in inside if X-U))
        premiums = []
        for z in outside:
            base = max([42 if G3-U else 0]+[w for w,A in single[z] if A-U])
            raised = max([multiple[z]]+[w for w,A in single[z] if not A-U])
            total += base
            premiums.append(max(0,raised-base))
        return total+sum(sorted(premiums, reverse=True)[:9])
    values = for_avoider(pair),for_avoider(G3)
    best.cache_clear()
    return pair,G3,G4,*values

def limits(c):
    # T and limits[l][r] in case ordinary cell (l,r) is uncovered.
    p = pivot
    data = defaultdict(int)
    for d in range(2,(N-1)//5+1):
        rate = P.Fraction(int(d in P.PRIMES))
        for j in range(d):
            same = c%d == j
            data[d,j] = P.get(1+(N-1-j)//d,H,Q,T if same else 0,
                              c//d if same else -1,rate,(p-j)//d,(p-j+d-1)//d)
    cap = [[0]*N for _ in range(p+1)]
    mx = 0
    for a in range(2):
        for b in range(3):
            other = P.lift(N,data,a,b)
            unit,col = P.ordinary(N,a,b)
            den = 3*unit
            F = [[0]*N for _ in range(N)]
            for l in range(N):
                total = 0
                for r in range(l+1,N):
                    total -= 4*col[l][r-l-1]+den*T*P.pairs(l,r,c)
                    if l<=p<=r and r-l>=5 and (r-l>=6 or l<=c<=r):
                        total += 4*den*Q
                    F[l][r] = total
            pre = [[0]*N for _ in range(N)]
            for l in range(1,N):
                running = pre[l-1][l-1]
                for r in range(l,N):
                    running = max(running,pre[l-1][r]+F[l-1][r])
                    pre[l][r] = running
            dp = [0]*N
            for l in range(N-2,-1,-1):
                for r in range(N-2,l,-1):
                    dp[r] = max(dp[r],dp[r+1])
                dp[l] = dp[l+1]
                for r in range(l+1,N):
                    dp[r] += F[l][r]
                if l<=p:
                    running = pre[l][l]+dp[l]
                    for r in range(l+1,N):
                        cap[l][r] = max(cap[l][r],other+running//den)
                        running = max(running,dp[r]+pre[l][r])
            mx = max(mx,other+max(dp)//den)
    assert mx == P.crt6(N,H,Q,T,c,p)
    return mx,cap

class Ranking:
    def __init__(self,M):
        self.M = M
        self.at = incidence(M)
        self.G = nonneighbors(M,self.at)
        self.extra = [0]*N
        self.obstruct = defaultdict(int)
        self.full = (1<<len(M))-1
        for i,row in enumerate(M):
            v,m = row[0],row[-1]
            Y = [j for j in range(N) if (m>>j)&1]
            if v<16:
                count = Counter(y for triple in unspanned(Y) for y in triple)
                for c in Y:
                    if T*count[c] < 4*(Q-v):
                        self.extra[c] |= 1<<i
            for a,b,d in zip(Y,Y[1:],Y[2:]):
                if a+d != 2*b:
                    self.obstruct[min(a,pivot),max(d,pivot)] |= 1<<i
    def initial(self,c,S):
        U = self.full
        if S:
            U = 0
            for x in S:
                U |= self.at[x]
        return U & (~self.at[c] | self.extra[c])
    def color(self,U):
        weight = 0
        while U:
            weight += Q-self.M[(U&-U).bit_length()-1][0]
            choices = U
            while choices:
                bit = choices & -choices
                U -= bit
                choices &= self.G[bit.bit_length()-1]
        return 4*weight

def test(c,first,alternate,forms):
    p = pivot
    F = rooted(c,forms)
    mx,cap = limits(c)
    triples = comb(N-1,2)-c//2-(N-1-c)//2-min(c,N-1-c)
    budget = 4*(Q*(comb(N,2)+(N+3)//4+1)-P.net(N)-P.overlaps(N))-T*triples-F
    cuts = sorted((cap[l][r],l,r,U) for (l,r),U in first.obstruct.items())
    calls = 0
    fallbacks = 0
    count = 0
    minimum = 10**9
    def walk(S,reserve):
        nonlocal calls,fallbacks,count,minimum
        count += 1
        U = first.initial(c,S)
        low = -10**9
        j = 0
        while True:
            while j<len(cuts) and cuts[j][0]<low:
                U &= ~cuts[j][3]
                j += 1
            new = budget-reserve-first.color(U)
            calls += 1
            if new<=low:
                other = alternate()
                V = other.initial(c,S)
                for _,l,r,_ in cuts[:j]:
                    V &= ~other.obstruct[l,r]
                new = max(new,budget-reserve-other.color(V))
                fallbacks += 1
            if new<=low:
                raise ArithmeticError(('OPEN',c,S,reserve,low,new))
            if new>mx:
                minimum = min(minimum,new-mx)
                return
            low = new
    groups = [reserves(c,d) for d in range(N) if d!=c]
    # If any active row misses G4, every short member uses a different
    # exterior position of that row. The row has at most nine positions.
    rmax = 9*4*Q
    walk(None,rmax)
    for pair,G3,G4,r2,r3 in groups:
        walk(G4,r3)
        walk(G3,r2)
        walk(pair,R)
    assert count == 124
    print('root',c,'six',F,'reserve4',rmax,'cases',count,'steps',calls,'extra',fallbacks,'least terminal',minimum,flush=True)
    return count,calls,fallbacks,minimum

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    from argparse import ArgumentParser
    parser = ArgumentParser()
    parser.add_argument('--shapes', type=Path, default=here.parents[2]/'independent-shapes.txt')
    parser.add_argument('--roots', nargs='+', type=int)
    args = parser.parse_args()
    M = candidates(args.shapes)
    first = Ranking(M)
    @cache
    def alternate():
        return Ranking(sorted(M,key=lambda x:(x[0],x[1],x[2],x[4],x[3])))
    forms = rooted_list()
    roots = range(N) if args.roots is None else args.roots
    assert all(0<=c<N for c in roots)
    rows = [test(c,first,alternate,forms) for c in roots]
    total = sum(x[0] for x in rows)
    if args.roots is None:
        assert total == 42*124
        print('PASS 42 7 7 20 6 roots',len(rows),'cases',total,'steps',sum(x[1] for x in rows),
              'extra',sum(x[2] for x in rows),'least terminal',min(x[3]for x in rows))
    else:
        print('PARTIAL',len(rows),total)
