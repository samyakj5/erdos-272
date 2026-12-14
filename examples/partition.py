"""Check the parameter ranges in the guide to Erdős problem 272.

Run with python3 -I -B partition.py. Requires only the standard library.
These counts test the partition. They cannot certify a bound used in any
one part. REPLAY.md lists the mathematical and computational checks.
"""

from collections import Counter
from math import comb


def height(n):
    return 1 + n // 2


def common_exclusions(n, k, h):
    """Return membership in the two large ranges of Section 6."""
    threshold = 11 if n < 150 else 12 if n < 210 else 13 if n < 258 else 16
    first = k >= (5 if n < 70 else 4) and h >= threshold
    second = (k >= 7 or (k >= 5 and (h >= 12 or n >= 150))
              or (k == 4 and 150 <= n <= 181))
    return first, second


def triples():
    """Return a disjoint census, counting alternatives of a triple together."""
    low = Counter()
    rest = Counter()
    bands = (
        (4, 4, 22, 69, height),
        (4, 4, 70, 149, lambda n: 10),
        (4, 4, 182, 209, lambda n: 11),
        (4, 4, 210, 257, lambda n: 12),
        (4, 4, 258, 299, lambda n: 15),
        (5, 6, 22, 59, lambda n: 10),
        (5, 6, 60, 79, lambda n: 10),
        (5, 6, 80, 149, lambda n: 10),
    )
    for n in range(22, 300):
        for h in range(3, height(n) + 1):
            if h == 3:
                low["equal"] += 1
            elif n <= 51:
                low["5.20"] += 1
            elif n <= 91 and h <= 20:
                low["5.16"] += 1
            else:
                low["5.13"] += 1
            for k in range(4, h + 1):
                excluded = any(common_exclusions(n, k, h))
                hits = [lo for kl, ku, lo, hi, cap in bands
                        if kl <= k <= ku and lo <= n <= hi and h <= cap(n)]
                assert len(hits) + int(excluded) == 1, (n, k, h, hits, excluded)
                if excluded:
                    rest["common"] += 1
                else:
                    rest[min(k, 5), hits[0]] += 1
    assert low == {"equal": 278, "5.20": 480, "5.16": 680, "5.13": 20524}
    assert rest == {"common": 1076196,
                    (4, 22): 984, (4, 70): 560, (4, 182): 224,
                    (4, 210): 432, (4, 258): 504,
                    (5, 22): 418, (5, 60): 220, (5, 80): 770}
    assert sum(rest.values()) == sum(comb(height(n) - 2, 2)
                                     for n in range(22, 300)) == 1080308
    print("Three, equal and unequal", low["equal"], sum(low.values()) - low["equal"])
    print("At least four, union and two residual ranges", rest["common"],
          sum(rest[4, n] for n in range(22, 300)),
          sum(rest[5, n] for n in range(22, 300)))


def equal_three():
    """Check the direct estimate displayed in the guide, for n at least 94."""
    margins = []
    for n in range(94, 300):
        intervals = sum(((2 + (n - 1) // step) ** 2 // 4) - 3
                        for step in range(1, (n - 1) // 2 + 1))
        margin = comb(n, 2) + (n + 3) // 4 - (intervals + 7*n - 25)
        assert margin >= 0, (n, margin)
        margins.append((margin, n))
    print("94 through 299. Smallest slack and a board attaining it", min(margins))


def reflection():
    """Each orbit has one or two vertices. Count fixed sets by whole pairs."""
    def orbits(sizes):
        total = sum(comb(21, j) for j in sizes)
        fixed = sum(comb(10, j // 2) for j in sizes)
        assert (total - fixed) % 2 == 0
        return total, fixed, (total + fixed) // 2
    assert orbits(range(3)) == (232, 12, 122)
    assert orbits(range(4)) == (1562, 22, 792)
    assert orbits([4]) == (5985, 45, 3015)
    print("21 points. Roots of size at most three and size four", 792, 3015)


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    reflection()
    equal_three()
    triples()
