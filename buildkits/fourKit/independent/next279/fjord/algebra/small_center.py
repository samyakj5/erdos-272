"""Integer certificate for small-center.md, with 2200 ≤ n ≤ 5000."""
from math import isqrt
from itertools import accumulate

def up(a, b):
    return (a + b - 1) // b

def ceilroot(a):
    return 1 + isqrt(a - 1) if a else 0

def budget(n):
    return n * (n - 1) // 2 + (n + 3) // 4
S = 2520
MAX = 5000
pr = [[] for _ in range(MAX + 1)]
div = [[] for _ in range(MAX + 1)]
phi = list(range(MAX + 1))
reg = [0] * (MAX + 1)
for u in range(2, MAX + 1):
    if not pr[u]:
        for g in range(u, MAX + 1, u):
            pr[g].append(u)
            phi[g] -= phi[g] // u
    for g in range(u, MAX + 1, u):
        div[g].append(u)
for n in range(3, MAX + 1):
    reg[n] = reg[n - 1] + sum(((u + 2) ** 2 // 4 - (3 if u == 2 else (u + 1) ** 2 // 4) for u in div[n - 1]))
R = [4 * (budget(n) - reg[n]) - 13 for n in range(MAX + 1)]

class Metrics:
    """Collect the weighted ray and rooted exception allowances on the larger board."""


    def __init__(self, M):
        self.M = M
        self.covers = {}
        self.ebins = {}
        self.top = {}
        self.evs = []
        for g in range(2, M):
            r = []
            ev = []
            for u in div[g]:
                pure = 0
                frac = 0
                if len(pr[u]) >= 2:
                    ev.append((1, u - phi[u]))
                for q in pr[u]:
                    m = g // u * q
                    amt = min(2, (M - 1 - g) // m)
                    pure += amt
                    frac += amt * (60 // len(pr[m]))
                if pure:
                    ev.append((pure, u + 1))
                a = sum((p < pr[u][0] or (p == pr[u][0] and len(pr[u]) >= 2) for p in pr[g // u]))
                if a + pure:
                    r.append((60 * (a + pure), 60 * phi[u] + frac))
            self.covers[g] = r
            self.evs.append(ev)


    def costs(self, t, H):
        if t not in self.top:
            a = sorted((sum((max(0, x * t - y) for x, y in entries)) for entries in self.covers.values()), reverse=True)
            self.top[t] = [0] + list(accumulate((q for x in a for q in [x, x])))
        return H * (self.M - 2) + self.top[t][H] // 60


    def event(self, K):
        if K not in self.ebins:
            prices = [0] + [min(S, up((K - 1) * S, u)) for u in range(1, self.M + 1)]
            a = [0, 0] + [sum((c * prices[u] for c, u in row)) for row in self.evs]
            p = list(accumulate(a))
            self.ebins[K] = up(ceilroot(sum(((x + y) ** 2 for x, y in zip(p, reversed(p))))), S)
        return self.ebins[K]

def ecap(N, M, s, k, d, d4):
    """Number of eligible fringe positions from long intervals and the missing pairs."""
    h = (k - 2 * s - 3) * d + 2
    u = min((N + 1) // 2, h - 1)
    e = M
    if 2 * u * u > d4:
        e = min(e, u - isqrt(u * u - (d4 + 1) // 2))
    if h < N and h * (2 * N - h) > d4:
        e = min(e, h + d4 // (4 * h))
    return e

def near_one(M, k, s, b, d, e):
    """All caps on the count of small-fringe rows of a fixed step."""
    a = k - 2 * s - 1
    L = k - s
    g = M // a
    v = b // a
    if not e:
        return 0
    w = min(b, e // d + 2)
    D = min(e * v, e * b // (k - 3), 2 * e + (w + 2 * s) * v)
    if b <= 2 * L - s - 2:
        D = min(D, e)
    h = (w + s) * v
    direct = min(4 * e, e * b // (k - 3)) + 2 * (w + s) * g
    best = min(d * D, e * g, direct)
    T = max((2 * s + 1) * h, D + (2 * s - 1) * h) + s * (g - 1)
    best = min(best, T)
    B = 4 * e + 1 + s * (g - 1)
    C = B + 4 * e
    best = min(best, (C + isqrt(C * C + (s - 1) * B * B)) // 2)
    B = 2 * e + 3 * s * g + 1 - s
    C = B + (3 if k >= 4 * s + 2 else 4) * e + 2 * s * g
    best = min(best, (C + isqrt(C * C + (s - 1) * B * B)) // 2)
    if s == 1 and L >= 9:
        best = min(best, 2 * e + 9 * (2 + 2 * (b - 1) // (L - 3)) + 13 + max(0, g - 4))
    return best

def near(N, M, K, s, d4):
    if s == 0:
        return 0
    return sum((near_one(M, K, s, (M - 1) // d + 1, d, ecap(N, M, s, K, d, d4)) for d in range(1, (M - 1) // (K - s - 1) + 1)))

def count(N, C, K, H, limit=12):
    """Cover consecutive ranges of the integer deficit (n+1)²−4A₁."""
    M = C.M
    if H >= 2 * M // 25:
        H = 2 * M // 25
        if K > H:
            return [0, 0, 0]
    spare = min(R[N:M + 1]) - 4 * H - 2 * H * (2 * M - H - 3)
    if 4 * H ** 2 * (M - 2) <= spare:
        return [0, 0, 0]
    d4 = (M + 1) ** 2
    assert K >= 3
    nevents = C.event(K)
    T = min(limit, (K - 2) // 3 + 1)
    caps = [0] + [H * C.costs(t, H) for t in range(1, T + 1)]
    c = 0
    worst = 10 ** 40
    step = 0
    while d4 > 0:
        e0 = min(ceilroot(M ** 5), ceilroot(up(M ** 3 * d4 + 3 * M * d4 * d4, 2)))
        best = 10 ** 40
        w = w2 = 0
        for t in range(1, T + 1):
            m = near(N, M, K, t - 1, d4)
            w += m
            w2 += (K - 2 * t) * m
            a = (caps[t] + w) // t
            b = (e0 // 2 + t * nevents + w2) // (t * (K - 1 - t))
            if min(a, b) < best:
                best = min(a, b)
                opt = t
            if t > opt + 1 and m >= best:
                break
        gap = d4 - 4 * best + spare
        if gap < worst:
            worst = gap
            step = d4
        if gap < 0:
            raise AssertionError((N, M, K, H, d4))
        c += 1
        d4 = d4 - gap - 1
    return [c, worst, step]

def main():
    if not __debug__:
        raise RuntimeError('Python assertions are disabled')
    ends = [2205, 2210, 2215, 2220, 2225, 2230, 2240, 2250, 2270, 2300, 2350, 2400, 2500, 2570, 2650, 2760, 2880, 3000, 3130, 3265, 3405, 3550, 3700, 3855, 4020, 4200, 4380, 4570, 4770, 5000]
    Hlist = [*range(12, 40), 41, 44, 48, 53, 59, 66, 74, 84, 99, 115, 132, 150, 168, 180, 200, 225, 245, 270, 305, 345, 390, 400]
    N = 2200
    total = 0
    least = None
    for M in ends:
        assert N <= M <= MAX
        c = Metrics(M)
        K = 2
        a = 0
        for H in Hlist:
            assert H >= K
            steps, gap, d = count(N, c, K, H)
            a += steps
            if d:
                cur = (gap * 1000000 // (4 * M ** 2), N, M, K, H, d)
                least = cur if least is None else min(least, cur)
            K = H + 1
            if H >= 2 * M // 25:
                break
        assert K > 2 * M // 25
        print(N, M, a)
        total += a
        N = M + 1
    assert N == 5001
    print('Deficit bands verified', total)
    print('Smallest normalized gap in millionths and parameters', least)
if __name__ == '__main__':
    main()
