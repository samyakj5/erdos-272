"""Divisor-ideal prices for n=61, minimum size 7 and clipping at 2."""
from functools import lru_cache
from itertools import combinations
from math import comb, gcd

N, K, T = 61, 7, 2
b = K - T
s = b + 1


def subsets(items):
    seq = sorted(items)
    for size in range(len(seq) + 1):
        for choice in combinations(seq, size):
            yield frozenset(choice)


def closed(A, universe):
    return all(y % x for x in universe - A for y in A)


proper = {u: frozenset(i for i in range(2, u) if u % i == 0)
          for u in range(2, N)}
primes = {u for u in proper if not proper[u]}
phi = {u: sum(gcd(u, i) == 1 for i in range(1, u)) for u in proper}


def price(g, divisors, D):
    """Here D omits order 1. Its step g is marked separately."""
    J = T * sum(proper[u] <= D and len(primes & proper[u]) >= 2
                for u in divisors - D)
    I = 2 + sum(phi[u] for u in D)
    outside = {v: sum(phi[u] for u in D if v % u) for v in D}
    V0 = max(I, s + (s + 1) // 3)
    reach = {a: min(2*T, (N-1-g) // (g//a)) for a in D | {1}}

    # Immediate extensions and the simultaneous occupancy deduction.
    nu = {a: sum(a*p in D for p in primes) for a in reach}
    groups = {a for a in reach if nu[a]}
    width = max(len(A) for A in subsets(D)
                if all(y % x for x, y in combinations(sorted(A), 2)))
    delta = {a: (reach[a] if a % 2 else (reach[a]+1)//2) for a in groups}
    ordinary = sum(nu[a]*reach[a] - delta[a] for a in groups)
    saving = 0
    for A in subsets(groups):
        if closed(A, groups):
            total = sum(nu[a]*reach[a] for a in A)
            saving = max(saving, (total+width-1)//width - sum(delta[a] for a in A))
    first = J + b - I + ordinary - saving

    @lru_cache(None)
    def star(P):
        result = 0
        for a, r in reach.items():
            ratios = {u//a for u in P if u > a and u % a == 0}
            w = max(len(Z) for Z in subsets(ratios)
                    if all(gcd(x, y) == 1 for x, y in combinations(Z, 2)))
            result += r*w
        return result

    eligible = frozenset(u for u in D if 1 + (N-1)//(g//u) >= s)
    second = max(J + b - V + star(frozenset(
        u for u in eligible if s + outside[u] <= V))
        for V in range(V0, N+1))

    P, third = eligible, J + b - V0
    while P:
        value, v = min(
            (J - outside[max(C)] + star(P-C), max(C))
            for C in subsets(P) if C
            if all(y % x == 0 for x, y in combinations(sorted(C), 2)))
        third = max(third, value)
        P = P - {v}

    excess = max(0, min(first, second, third))
    fee = J - (I-2) + ordinary - saving
    assert excess <= b - 2 + max(0, fee)
    return excess


def main():
    eps, items = {}, []
    for g in range(1, N):
        divisors = frozenset(i for i in range(2, g+1) if g % i == 0)
        for D in subsets(divisors):
            if len(primes & D) < 2 or not closed(D, divisors):
                continue
            value = price(g, divisors, D)
            if value:
                eps[g] = max(eps.get(g, 0), value)
                items.append((frozenset(g//u for u in D | {1}), value))

    # One side, with each step used at most once. Size counts selected gaps.
    best = {(frozenset(), 0): 0}
    for marks, value in items:
        for (used, size), old in list(best.items()):
            if size < 6 and used.isdisjoint(marks):
                key = (used | marks, size+1)
                best[key] = max(best.get(key, 0), old+value)
    one = [max(v for (_, size), v in best.items() if size <= r) for r in range(7)]
    both = [max(one[i]+one[r-i] for i in range(r+1)) for r in range(7)]
    # Positive excess <= 3 + positive ordinary fee, with identical marks.
    # The base increase from 56 to 59 absorbs three per slot, so the
    # clipped price is at most C_2, even with multiplier bounds.
    F = [r*(N-b) - comb(r, 2) + both[r] for r in range(7)]

    supply = comb(31, 2)*(N-b) + 31*sum(eps.values())
    lines = (N-1)//5 + 3 + 5
    Q = supply + 6*lines*(F[1]-25)
    four = (Q + 12*F[1])//21
    five = (Q + 11*F[1] + 30*(F[1]-21))//21
    plane = max(four, five-10)
    base = 25*(N-b-1) - 10*comb(5, 2)
    through = F[6]-F[5]+5
    array = min(F[5]-F[4]+4, N-b)-1

    print("Positive excess by gap", eps, "sum", sum(eps.values()))
    print("One direction", one, "both directions", both)
    print("F_2(7,r) for r=0..6", F)
    print("Pair supply", supply, "whole traces", lines, "Q", Q)
    print("Four added lines", four, "five added lines", five,
          "adjusted", five-10, "plane bound", plane)
    print("Array base", base, "through marginal", through, "array marginal", array)

    assert eps == {6:4, 10:2, 12:6, 14:1, 15:1, 18:2, 20:1, 24:2, 30:3, 60:2}
    assert F == [0, 62, 123, 177, 230, 282, 333]
    assert (sum(eps.values()), supply, lines, Q) == (24, 26784, 20, 31224)
    assert (four, five, five-10, plane) == (1522, 1577, 1567, 1567)
    assert (base, through, array) == (1275, 56, 55)


if __name__ == "__main__":
    main()
