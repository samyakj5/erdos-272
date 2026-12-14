"""Offline replay of the two-anchor price at B=4 and list costs through 69.

Run python3 -IBu check69.py in the staged directory, with CPython 3.11+.
The two original source modules supply enumeration functions only. In
particular the earlier pair_fee diagnostic does not check the enlarged table.
No archive of previous numerical successes is required.
"""
from hashlib import sha256
from math import comb
from pathlib import Path
import json
import runpy
import sys

N = 69
B = 4
SOURCE_DIGESTS = {
    "fixed_pair69.py": "0ad54c1cac8ce079e4b306af4371e84f082c1d5011bbe4e0e89d7a6eca320726",
    "cover.py": "7ae20868c341a221dd48ed0597c3d8b7629ec8d05880d2fcd4a67327bcb39f85",
}
# Identity of the single PATTERNS line, including its terminal newline.
PATTERNS_SHA = "5c9ce6f5a89adfd445c2bb534dbd73b3201a19045de48dbc5345eabca7c58d06"


def load(name):
    path = Path(__file__).resolve().with_name(name)
    assert sha256(path.read_bytes()).hexdigest() == SOURCE_DIGESTS[name], name
    return runpy.run_path(str(path), run_name="enumeration")


def anchored_price(row, g):
    """Direct check of a generated row's weight using its actual positions."""
    assert 0 in row and g in row and max(row) - min(row) < N
    longest = 2
    for d in range(1, g + 1):
        if g % d or not all(i in row for i in range(d, g, d)):
            continue
        lo, hi = 0, g
        while lo - d in row:
            lo -= d
        while hi + d in row:
            hi += d
        longest = max(longest, 1 + (hi - lo) // d)
    return max(0, min(2, len(row) - max(B, longest)))


def supports():
    pair = load("fixed_pair69.py")
    records = {}
    raw = remaining = visits = 0
    for g in range(1, N):
        rows = pair["generate"](N, g, [(B, 2)])[B, 2]
        raw += len(rows)
        for mask, price in rows:
            row = {i + 1 - N for i in pair["bits"](mask)}
            assert anchored_price(row, g) == price > 0, (g, row, price)
        kept = pair["prune"](N, g, rows)
        remaining += len(kept)
        calls, out = pair["check"](N, g, B, 2, kept)
        visits += calls
        if out:
            records[g] = sorted((tuple(i + 1 - N for i in pair["bits"](m)), e)
                                for m, e in out.items())
    assert (raw, remaining, visits) == (87465, 18682, 1932160)
    assert {g: len(v) for g, v in records.items()} == {
        6: 12, 10: 2, 12: 15, 15: 2, 18: 7, 24: 2, 30: 2
    }
    line = "PATTERNS " + json.dumps({B: records}, sort_keys=True) + "\n"
    assert sha256(line.encode("ascii")).hexdigest() == PATTERNS_SHA
    print("Rows", raw, "after deletion", remaining, "visits", visits)
    return records


def through59(g, a, d):
    if g == 6:
        return int((a >= 3 and d >= 6) or d >= 12) + (a >= 3 and d >= 12) + (a >= 12)
    if g == 10:
        return int(a >= 20)
    if g == 12:
        return int((a >= 6 and d >= 12) or d >= 24) + (a >= 6 and d >= 24)
    if g == 18:
        return int((a >= 9 and d >= 18) or d >= 36)
    return 0


def addition(g, a, d):
    return int({12: a >= 24, 15: a >= 15 and d >= 30, 18: a >= 9 and d >= 36,
                24: a >= 12 and d >= 24, 30: d >= 30}.get(g, False))


def extremal_pairs(records):
    # Minimal exterior lengths for each threshold on the positive excess.
    expected = {
        6:  (((0, 12), (3, 6)), ((3, 12),), ((12, 12),)),
        10: (((20, 20),),),
        12: (((0, 24), (6, 12)), ((6, 24),), ((24, 24),)),
        15: (((15, 30),),),
        18: (((0, 36), (9, 18)), ((9, 36),)),
        24: (((12, 24),),),
        30: (((0, 30),),),
    }
    assert records.keys() == expected.keys()
    for g, pairs in records.items():
        assert max(e for D, e in pairs) == len(expected[g])
        for level, target in enumerate(expected[g], 1):
            lengths = {tuple(sorted((-min(D), max(D) - g))) for D, e in pairs if e >= level}
            minimal = tuple(sorted((a, d) for a, d in lengths
                                   if not any(b <= a and f <= d and (b, f) != (a, d)
                                              for b, f in lengths)))
            assert minimal == target, (g, level, minimal)
            for a, d in minimal:
                assert through59(g, a, d) + addition(g, a, d) >= level


def placements(records):
    count = tested = needed = 0
    for g, pairs in records.items():
        for D, excess in pairs:
            assert 0 in D and g in D and excess > 0
            count += 1
            span = max(D) - min(D)
            assert span < N
            start = tested
            for n in range(span + 1, N + 1):
                # x+D must lie in [0,n-1]. Both endpoints are allowed.
                for x in range(-min(D), n - max(D)):
                    a, d = sorted((x, n - 1 - x - g))
                    old = through59(g, a, d)
                    extra = addition(g, a, d)
                    assert n > 59 or extra == 0
                    assert old + extra >= excess, (D, excess, n, x, g, a, d)
                    tested += 1
                    needed += old < excess
            assert tested - start == comb(N + 1 - span, 2)
    assert (count, tested, needed) == (42, 20465, 447)
    print("Supports", count, "placements", tested, "requiring the additions", needed)


def list_costs():
    cover = load("cover.py")
    # At one position no progression of three or more terms exists.
    costs = [0]
    for size, expected in enumerate((0, 2, 3, 6, 8), start=2):
        triples, all_lengths = cover["constants"](N, size)
        assert triples == all_lengths == expected, (size, triples, all_lengths)
        costs.append(all_lengths)
    print("List costs", tuple(costs))


if __name__ == "__main__":
    if not __debug__ or sys.version_info < (3, 11):
        raise RuntimeError("Use Python 3.11+ with assertions enabled")
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 -IBu check69.py")
    records = supports()
    extremal_pairs(records)
    placements(records)
    list_costs()
    print("PASS anchored price at B=4 and list costs through 69")
