"""Check the finite 22..24 ledger and its fallback. Pure Python 3.10+, no solver imports."""
import argparse
import json
import ast
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import re

BOARDS = (22, 23, 24)
TRIALS = ((4, 0), (3, 0), (3, 1), (4, 1))
DIGEST = '22fae50fb722a76d4e239990b8aadf8bb8be53994ac48a174c452cd10d6977d2'
SOURCES = {
    'arched.cpp': 'cff79197eec2186326c928392751964855a2d7fabdfd888e78409f7492684587',
    'arched.py': '93b3ba2357186717d0a8ddaa455a71c263d3d28aa7eb216fdd0342ba604e2a3d',
    'arched7.py': '59ddd8767d4f6e979666122eaca17366dc44f3d5504b1914248bb39a0de3875e',
    'build.sh': 'c707abdb83da8ccff3479d2aeda04b0401aeefa1b3034b36703171633d2ba696',
    'forest.cpp': '1e501a853d0244e60e663b7024b6c5a2823aa7aa4ac4f0f40ef2bf93f416e24a',
    'forest.h': '5339e8a895023277b1e56c21e85312d975335e799f869f302ceb15698e571bc7',
    'forms.log': 'de96101ce95b0a781231c07895bf2867759e80bd8dacc339cc608e54a7519203',
    'forms.py': '2d4501902773301ab31f18025f466f8e4250104d09b8df6418f088439dfba30b',
    'forms24.txt': '1425242176494e94fe362aefad976ae9eedff123b9107596692bc68b3d8506cd',
    'honey.py': '2dd116fc6661623b2efabe03cafaf261bcdbff9f290a9faf8422fdc9753914ea',
    'iris.cpp': 'e49c004cb9742d085e0dd78d367e9a42cac3086c82b154715c3f9cf1b9214fbd',
    'iris.py': '81e925a4ba534303f6d8c6d3259775c2d1e15edc13f7de18fc904aa5876a9e18',
    'orchid.cpp': '99521e4fdf298edb38167d96309ebf029358972c9c55a0c503fda6a228ae34bf',
    'orchid_cones.cpp': '8d97c6af93e89cf19842e1d9161625a2d26741d829775302b521a79a8d5cacbf',
    'orchid_foliage.cpp': '45156cbbab16df86e29692a7eedd4676404852a8ec68bebf6774553a730d8cd0',
    'orchid_shrink.cpp': 'fbd989725013f73a77417293e4bdf2d85fad77f8e51514c7bea04e710d3d79b9',
    'orchid_thicket.cpp': 'ca8b8f2816fa1911894f85b9bed72729c89575ddcf03c1f75df4f8c02c8b1e91',
    'pollen.py': 'e7d3df692ffba70397cb01eefb81068014b85be76cdffe03c34121812b27909e',
    'run.py': 'a5e693790f6a2e7bff25bb5d484121fba9c173d432fd422155846274849383c0',
}


def check(ok, *detail):
    if not ok:
        raise ValueError(detail)


def pivots(n):
    return range((n+1)//2)


def mask(terms):
    return sum(1 << j for j in terms)


def points(x):
    return [i for i in range(x.bit_length()) if x >> i & 1]


# All nonempty progression masks, including singletons.
AP = {mask(range(a, b+1, d)) for a in range(24) for b in range(a, 24)
      for d in range(1, 24) if (b-a) % d == 0}


def shapes(source):
    """Count spanned triples via the number of relatively prime inner indices."""
    by_end = [[] for _ in range(24)]
    for q in range(2, 8):
        phi = sum(gcd(i, q) == 1 for i in range(1, q))
        for z in range(24):
            for d in range(1, z//q+1):
                by_end[z].append((mask(range(z-q*d, z, d)), phi))
    counts, minima, kept, forms = Counter(), {}, [], {}

    def extend(x, h, v):
        if h >= 5 and x not in AP:
            check(v > 0, 'crooked without defect', x)
            counts[h] += 1
            minima[h] = min(v, minima.get(h, 100))
            if (h == 5 and v <= 8) or (h > 5 and v < 14):
                kept.append((x, v))
                if h > 5:
                    forms[x] = v
        if h < 8:
            for z in range(x.bit_length(), 24):
                # q is the number of steps in the smallest progression spanning
                # a triple ending at z. Its middle index i has gcd(i,q) = 1.
                spanned = sum(phi for sub, phi in by_end[z] if sub & x == sub)
                extend(x | (1 << z), h+1, v + comb(h, 2) - spanned)

    extend(1, 1, 0)
    for h in range(5, 9):
        check(counts[h] == comb(23, h-1) - 23//(h-1), 'normalized count', h)
    check(minima[7] >= 8 and minima[8] >= 14, minima)
    raw = [tuple(map(int, s.split())) for s in (source/'forms24.txt').read_text().splitlines()]
    check(sorted(forms.items()) == sorted(raw), 'form mask or cost mismatch')
    direct = [f'DIRECT {h} {counts[h]} minimum (capped at 14) {min(14, minima[h])}'
              for h in (6, 7, 8)]
    direct.append(f"{len(forms)} {SOURCES['forms24.txt']}")
    check((source/'forms.log').read_text().splitlines() == direct, 'forms.log')
    print('PASS normalized shapes (size, count, minimum)', [(h, counts[h], minima[h]) for h in range(5, 9)])
    print('PASS forms', len(forms), 'retained by size', sorted(Counter(x.bit_count() for x in forms).items()))
    return kept


def private(x):
    """Incidence lists of unspanned triples in one mask."""
    for i, j, k in combinations(points(x), 3):
        hull = mask(range(i, k+1, gcd(j-i, k-j)))
        if hull & x != hull:
            yield mask((i, j, k))


def rows(n, kept):
    result = []
    for m, v in kept:
        bad = tuple(private(m))
        check(len(bad) == v, 'independent hull count', m)
        for i in range(n+1-m.bit_length()):
            result.append((m << i, i, i+m.bit_length()-1, tuple(y << i for y in bad)))
    size = comb(n, 5) + sum(x.bit_count() > 5 for x, *_ in result)
    return size, result


def cap(x, pair, t, candidates, initial):
    total, charges = 0, {}
    for y in candidates:
        if y & pair != pair or (y != x and x & y not in AP):
            continue
        fee = max(0, 42 - sum(3 + t*(x & z).bit_count() for z in private(y)))
        marks = [i for i in points(y & ~pair) if pair | (1 << i) not in AP]
        if not marks or (initial and y == x):
            total += fee
        else:
            for i in marks:
                charges[i] = max(charges.get(i, 0), Fraction(fee, len(marks)))
    return int(total + sum(charges.values()))


def check_hold(n, p, x, issues, retained):
    check(len(issues) == 4 and all(type(row) is tuple and len(row) == 6
          and all(type(z) is int and z > 0 for z in row) for row in issues), 'incomplete trial', x)
    check(issues[0][:5] == issues[3][:5] and issues[1][:5] == issues[2][:5], 'trial disagreement', x)
    triples = [mask(T) for T in combinations(range(n), 3) if mask(T) not in AP]
    pairs = [mask(cd) for cd in combinations(points(x), 2)]
    short = [mask(Y) for Y in combinations(range(n), 4) if Y[0] <= p <= Y[-1]]
    rows_hit = [tuple((z & x).bit_count() for z in bad)
                for y, lo, hi, bad in retained if lo <= p <= hi and x & y in AP]
    for j, ((t, level), (b, s, length, grid, color, upper)) in enumerate(zip(TRIALS, issues)):
        target = 42*(comb(n, 2) + (n+3)//4 + 1)
        supply = sum(3 + t*(x & z).bit_count() for z in triples)
        check(b == target-supply, 'budget', p, x, j)
        if not level:
            check(s == max(cap(x, pair, t, short, True) for pair in pairs), 'short cap', p, x, j)
            want = sum(3*len(inc)+t*sum(inc) < 42 for inc in rows_hit)
            check(length == want and length <= 12000, 'candidate count', p, x, j)
        check(grid <= b-s-1 < min(upper, grid+color), 'unsettled trial inconsistent', p, x, j)


def fallback(p, holds):
    if not holds:
        return 0
    # Independent coarse bound using only the third joint upper bound.
    gap = min(issues[2][0] - issues[2][5] for issues in holds.values())
    check(gap > 42*len(holds), 'coarse fallback insufficient', p, gap)
    print('PASS coarse fallback p', p, 'minimum required', gap, 'maximum available', 42*len(holds))
    # Also reproduce the full simultaneous elimination with rational charges.
    live, rounds = dict(holds), 0
    while live:
        survivors = {}
        for x, issues in live.items():
            for cd in combinations(points(x), 2):
                if all(upper + cap(x, mask(cd), t, live, False) >= b
                       for (t, _), (b, _, _, _, _, upper) in zip(TRIALS, issues)):
                    survivors[x] = issues
                    break
        check(len(survivors) < len(live), 'fallback stalled', p, list(live))
        live, rounds = survivors, rounds + 1
    return rounds


def span_count(n, p):
    return sum(comb(n, h)-comb(p, h)-comb(n-p-1, h) for h in (2, 3, 4))


def short_receipt(n, p, lines, size, retained):
    want = span_count(n, p)
    check(lines[0] == f'input {n} {size} {len(retained)}', 'input', n, p)
    holds, prev, last = {}, [0]*6, 0
    expected_step = 1000
    for j, line in enumerate(lines[1:-1], 1):
        if line.startswith('hold '):
            check(line.startswith(f'hold {n} {p} ') and j < len(lines)-2, 'hold key', line)
            tag, _, _, raw_x, data = line.split(' ', 4)
            x, issues = int(raw_x), ast.literal_eval(data)
            check(0 < x < 1 << n and x.bit_count() == 4 and x not in holds, 'hold mask', line)
            rank = sum(1 for h in (2, 3, 4) for T in combinations(range(n), h)
                       if T[0] <= p <= T[-1] and (h < 4 or T <= tuple(points(x))))
            check(min(points(x)) <= p <= max(points(x)) and last < rank <= expected_step, 'hold position', x)
            check_hold(n, p, x, issues, retained)
            last, holds[x] = rank, issues
            continue
        terminal = j == len(lines)-2
        prefix = (('FAIL' if holds else 'PASS') + f' {n} {p} 0 {want} '
                  if terminal else f'step {n} {p} {expected_step} ')
        check(line.startswith(prefix), 'step or summary', n, p, prefix, line)
        raw, bad = line[len(prefix):].rsplit(' ', 1)
        ok = ast.literal_eval(raw)
        count = want if terminal else expected_step
        check(type(ok) is list and len(ok) == 6 and ok[4:] == [0, 0] and
              all(type(v) is int and v >= v0 for v0, v in zip(prev, ok)) and
              int(bad) == len(holds) == count-sum(ok), 'trial counts', line)
        prev, last = ok, count
        if not terminal:
            expected_step += 1000
    check(last == want and expected_step == 1000*(want//1000+1), 'incomplete summary', n, p)
    rounds = fallback(p, holds)
    check(lines[-1] == f'PASS {n} {p} SHORT {want} {len(holds)} {rounds} 0 []', 'closure', lines[-1])
    return prev[:4] + [len(holds)]


def non_ap(n):
    return comb(n, 3)-(n-1)**2//4


def initial_arch(n, p):
    """Root threshold via forward prefix maxima over covered grid endpoints."""
    def h(delta):
        return delta-1-(delta+1)%2

    def grid(d, residue):
        points_d = list(range(residue % d, n, d))
        if len(points_d) < 5:
            return 0
        best = {points_d[0]: 0}
        for a in points_d:
            nxt, revenue, prefix = {}, 0, -10**9
            for b in points_d:
                prefix = max(prefix, best.get(b, -10**9))
                if b < a:
                    continue
                if b > a:
                    earn = int(b-a >= 4*d and a <= p <= b)*8
                    if d == 1:
                        revenue += 100*earn - 99*h(b-a)
                        for divisor, sign in ((2, 1), (3, 1), (6, -1)):
                            if (a-residue)%divisor == (b-residue)%divisor == 0:
                                revenue += 100*sign*h((b-a)//divisor)
                    else:
                        revenue += 5*(earn - (0 if d == 4 else h((b-a)//d)))
                nxt[b] = prefix + revenue
            best = nxt
        return max(best.values())

    prime_overlap = sum(non_ap((n+u*v-1)//(u*v)) for u, v in combinations((2, 3, 5, 7), 2))
    need = 5*(8*(comb(n, 2)+(n+3)//4+1) - non_ap(n) - prime_overlap)
    step5 = max(grid(5, j) for j in range(5))
    return need - step5 - max(grid(1, r)//20 + grid(2, r) + grid(3, r) + grid(4, r) for r in range(12))


def arch_receipt(n, lines, retained):
    check(lines[-1] == f'Verified [{n}]' and len(lines)-1 == len(pivots(n)), 'arched keys', n)
    visits = 0
    for line, p in zip(lines, reversed(pivots(n))):
        prefix = f'PASS {n} {p} 1 '
        check(line.startswith(prefix), 'arched result', line)
        data = ast.literal_eval(line[len(prefix):])
        check(type(data) is list and 4 <= len(data) <= 258 and all(type(v) is int and v > 0 for v in data), line)
        count, need, visited, *freq = data
        check(count == sum(lo <= p <= hi and len(bad) < 8 for _, lo, hi, bad in retained)
              and count <= 4096, 'arched candidate count', n, p)
        check(need == initial_arch(n, p), 'arched root threshold', line)
        check(freq[0] == 1 and sum(freq) == visited <= 5000000, 'arched depth counts', line)
        visits += visited
    return visits


def normalize(lines):
    elapsed, out = 0., []
    for line in lines:
        if line.startswith(('step ', 'PASS ', 'FAIL ')) and ' SHORT ' not in line:
            line, raw = line.rsplit(' ', 1)
            check(re.fullmatch(r'[0-9]+(?:\.[0-9]+)?', raw) and elapsed <= float(raw), 'elapsed', raw)
            elapsed = float(raw)
        out.append(line)
    return out


def ledger(records):
    expected = {f'{n}:{p}' for n in BOARDS for p in pivots(n)} | {f'{n}m' for n in BOARDS}
    check(set(records) == expected, 'unexpected or missing keys', set(records) ^ expected)
    print('PASS exact run keys', len(records))


def residual_inputs(records):
    root = Path(__file__).resolve().parent / 'residual'
    expected = []
    for p in (10, 11):
        for line in records[f'24:{p}']:
            if line.startswith('hold '):
                _, _, _, x, cases = line.split(' ', 4)
                low, high = ast.literal_eval(cases)[1:3]
                expected.append([p, int(x), low[0], low[2], low[-1], high[-1], low[1]])
    actual = [list(map(int, s.split())) for s in (root / 'last.in').read_text().splitlines()]
    check(expected == actual and len(actual) == 12, 'independent test inputs')


def verify(source, receipts):
    for name, digest in SOURCES.items():
        check(sha256((source/name).read_bytes()).hexdigest() == digest, 'changed source or input', name)
    print('PASS pinned sources, input and enumeration log', len(SOURCES))
    ledger(receipts)
    residual_inputs(receipts)
    kept = shapes(source)
    digest = sha256()

    def read(key):
        lines = receipts[key]
        check(type(lines) is list and all(type(z) is str for z in lines), 'malformed record', key)
        for line in lines:
            digest.update((line + '\n').encode('ascii'))
        return lines

    for n in BOARDS:
        size, retained = rows(n, kept)
        visits = arch_receipt(n, read(f'{n}m'), retained)
        trials = [short_receipt(n, p, read(f'{n}:{p}'), size, retained) for p in pivots(n)]
        counts = list(map(sum, zip(*trials)))
        print('PASS', n, 'pivots', len(trials), 'arched visits', visits, 'input', size, len(retained),
              'short witnesses', sum(counts), 'by trial', counts[:4], 'by fallback', counts[4])
    check(digest.hexdigest() == DIGEST, 'deterministic log digest', digest.hexdigest())
    print('PASS normalized SHA-256', DIGEST)
    print('Receipt audit complete. Native clique and weighted searches require a separate replay.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--source', type=Path, default=Path('tiny'))
    parser.add_argument('--records', type=Path, default=Path('boards22-24.json'))
    args = parser.parse_args()
    verify(args.source, json.loads(args.records.read_text()))
