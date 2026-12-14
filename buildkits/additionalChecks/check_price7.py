"""Regenerate the size-seven private-triple allowances, without a solver.

Use python3 -IB check_price7.py PATH, where PATH is the middle source kit
or its agents/algebra directory.  No generator or historical log is needed.
See the price-seven lemma for the reductions used here.
"""
from functools import cache
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import sys

N = 79
D = N - 1
# Six mandatory positions, two forbidden positions, payment at 23 and at 24.
PAT = (
    ((0, 2, 3, 4, 5, 6), (1, 7), 2, 3),
    ((0, 1, 2, 3, 4, 6), (-1, 5), 2, 3),
    ((0, 2, 3, 4, 6, 8), (-2, 10), 0, 1),
    ((0, 2, 4, 5, 6, 8), (-2, 10), 0, 1),
)


def candidates(m, L):
    """Translate one longest progression to zero."""
    f = m - L
    steps = range(1, D // (L - 1) + 1)
    for d in steps:
        P = frozenset(range(0, L*d, d))
        if f <= 2:
            extra = set(range(max(P) - D, D + 1)) - P - {-d, L*d}
            for labels in combinations(extra, f):
                yield P.union(labels)
        else:
            assert f == 3
            # With only one longest progression the denominator bound suffices.
            assert comb(m, 3) - {7: 11, 8: 28, 9: 50}[m] >= 24
            unions = set()
            for e in steps:
                for point in P:
                    for j in range(L):
                        start = point - j*e
                        U = P.union(range(start, start + L*e, e))
                        if (len(U) in (m-1, m) and max(U)-min(U) <= D
                                and -d not in U and L*d not in U):
                            unions.add(U)
            for U in unions:
                if len(U) == m:
                    yield U
                else:
                    for x in range(max(U)-D, min(U)+D+1):
                        if x not in U:
                            yield U | {x}


def encode(Y):
    return sum(1 << x for x in Y)


def private(Y, L):
    """Reject a longer AP. Count all the other APs by their steps."""
    v = comb(len(Y), 3)
    bits = encode(Y)
    for s in range(1, Y[-1]//2 + 1):
        runs = bits & (bits >> s)
        for j in range(2, L+1):
            runs &= bits >> (j*s)
            if not runs:
                break
            if j == L:
                return None
            v -= PHI[j]*runs.bit_count()
    return v


PHI = tuple(sum(gcd(i, j) == 1 for i in range(j)) for j in range(8))


def discount(Y, q):
    for A, _, w23, w24 in PAT:  # descending by payment
        for x in Y:
            for d in range(1, (Y[-1]-x)//A[-1]+1):
                if all(x + d*j in Y for j in A):
                    return w23 if q == 23 else w24
    return 0


def residual():
    out = {23: {}, 24: {}}
    for m, lengths in [(7, (4, 5, 6)), (8, (5, 6, 7)), (9, (6, 7))]:
        for L in lengths:
            for X in candidates(m, L):
                if max(X)-min(X) > D or gcd(*X) != 1:
                    continue  # 0 belongs to X
                lo = min(X)
                Y = tuple(sorted(x-lo for x in X))
                v = private(Y, L)
                if v is None or v >= 24:
                    continue
                for q in out:
                    p = 15 if m == L+1 else q
                    if (m, L) == (7, 5):
                        p -= discount(Y, q)
                    if v < p:
                        out[q][Y] = p-v
    return out


def radius(Y):
    return min(max(Y[-1]-x, z) for x, y, z in zip(Y, Y[1:], Y[2:])
               if x + z != 2*y)


def colors(cost):
    if not cost:
        return [0]
    u = max(Y[-1] for Y in cost)
    progressions = set()
    for a in range(2*u+1):
        for d in range(1, 2*u+2):
            bits = 0
            for x in range(a, 2*u+1, d):
                bits |= 1 << x
                progressions.add(bits)
    # Preorder the bits by decreasing weight, decreasing primitive mask,
    # increasing translation.  First choices use only the primitive order.
    shapes = sorted((encode(Y) for Y in cost), reverse=True)
    weights = {encode(Y): w for Y, w in cost.items()}
    rows = [(a << s, weights[a], a, s) for a in shapes for s in range(u+1)]
    rows.sort(key=lambda row: -row[1])
    first = {a: i for i, (_, _, a, s) in enumerate(rows) if s == 0}

    @cache
    def neighbors(i):
        x = rows[i][0]
        return sum(1 << j for j, row in enumerate(rows)
                   if i != j and (x & row[0]) in progressions)

    @cache
    def greedy(mask):
        forbidden = []
        total = 0
        while mask:
            bit = mask & -mask
            mask -= bit
            j = bit.bit_length()-1
            for t, banned in enumerate(forbidden):
                if not (bit & banned):
                    forbidden[t] |= neighbors(j)
                    break
            else:
                forbidden.append(neighbors(j))
                total += rows[j][1]
        return total

    T = [0]
    for b in range(1, 2*u+2):
        allowed = sum(1 << i for i, row in enumerate(rows)
                      if row[0].bit_length() <= b)
        best = T[-1]
        for a in shapes:
            if a.bit_length() <= b:
                i = first[a]
                allowed ^= 1 << i
                best = max(best, weights[a]+greedy(allowed & neighbors(i)))
        T.append(best)
    greedy.cache_clear()
    neighbors.cache_clear()
    return T


def shifted(x, pat, q):
    a, b, w23, w24 = pat
    return ({x+i for i in a}, {x+i for i in b}, w23 if q == 23 else w24)


def allowed(X, Y):
    A, B, _ = X
    C, E, _ = Y
    S = A & C
    if len(S) < 3:
        return True
    lo = min(S)
    step = gcd(*(x-lo for x in S))
    H = set(range(lo, max(S)+1, step))
    return (len(H) <= 5 and not (H & (B | E))
            and len(H-A) <= 1 and len(H-C) <= 1)


def lines(q):
    P = PAT[:2] if q == 23 else PAT
    # Enumerate by endpoint. Remember which choices are excluded in the future.
    rows = [shifted(r-p[0][-1], p, q) for r in range(N) for p in P if r >= p[0][-1]]
    F = [0]*(N+1)
    states = {0: 0}
    for i, X in enumerate(rows):
        ban = sum(1 << (j-i) for j in range(i+1, len(rows))
                  if not allowed(X, rows[j]))
        states2 = {}
        for mask, w in states.items():
            a = mask >> 1
            states2[a] = max(states2.get(a, 0), w)
            if not mask & 1:
                b = (mask | ban) >> 1
                states2[b] = max(states2.get(b, 0), w+X[2])
        states = states2
        F[max(X[0])+1] = max(states.values())

    hit = [shifted(8-z, p, q) for p in P for z in p[0]]

    @cache
    def choose(ids):
        if not ids:
            return 0
        i, *others = ids
        good = tuple(j for j in others if len(hit[i][0] & hit[j][0]) <= 2)
        return max(choose(tuple(others)), hit[i][2] + choose(good))

    return F, choose(tuple(range(len(hit))))


def main():
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Use python3 -IB check_price7.py PATH")
    path = Path(sys.argv[1]).resolve()
    if (path / 'agents/algebra').is_dir():
        path = path / 'agents/algebra'
    sys.path.insert(0, str(path))
    import gapfee7, hullfee7, weldlight7, weldtables7
    for module in (gapfee7, hullfee7, weldlight7, weldtables7):
        assert Path(module.__file__).resolve().parent == path
    C = residual()
    assert len(C[23]) == 89 and len(C[24]) == 153, tuple(map(len, C.values()))
    assert all(max(Y[-1] for Y in c) == 16 for c in C.values())
    assert all(6 <= radius(Y) <= 16 for Y in C[24])
    T23 = colors(C[23])
    assert T23 == gapfee7.TABLES[23], T23
    print(23, len(C[23]), T23[-1], flush=True)
    T24 = {}
    for i in range(6, 18):
        costs = {Y: w for Y, w in C[24].items() if radius(Y) >= i}
        T24[i] = colors(costs)
        print(24, i, len(costs), T24[i][-1], flush=True)
    assert T24 == weldtables7.PRICES and T24[6] == hullfee7.TABLE
    F23, H23 = lines(23)
    F24, H24 = lines(24)
    assert F23 == [2*x for x in gapfee7.byline(N)] and H23 == 4
    assert F24 == list(hullfee7.counts(N)) and H24 == hullfee7.through() == 7
    print('Line and through maxima', F23[-1], H23, F24[-1], H24, flush=True)

    for b in range(1, N+1):
        for u in range(b+1):
            def end(x):
                return F24[min(b, x+8)] if x else 0
            assert weldlight7.line(b, u) == min(F24[b], max(
                end(i)+end(u-i) for i in range(u+1)))

    for n in range(42, N+1):
        def aggregate(F, H, h):
            total = 0
            for d in range(1, (n-1)//6+1):
                values = sorted((F[len(range(r, n, d))] for r in range(d)), reverse=True)
                total += min(sum(values), max(sum(values[:3]), values[0]+h*H))
            return total
        def at(T, g):
            return T[min(len(T)-1, 1+(n-1)//g)]
        full = sum(at(T23, g) for g in range(1, n))
        for h in range(7, 11):
            assert gapfee7.charge(n, h, 23) == full + aggregate(F23, H23, h)
            assert weldlight7.geometrical(n, h, 0, 0) == aggregate(F24, H24, h)
        for R in range(n+1):
            total = sum(min(at(T24[i], g) for i in range(6, 18)
                            if i == 6 or (i-1)*g < R) for g in range(1, n))
            assert total == weldlight7.patterns(n, R)
    print('Verified size-seven residual tables, support bounds and fee checks.')


if __name__ == '__main__':
    main()
