"""Offline finite checks for the two-position and list prices."""
import argparse
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from math import comb
from pathlib import Path
from runpy import run_path
from types import SimpleNamespace

if not __debug__:
    raise RuntimeError("Enable assertions")

PINS = {
    "fixed_pair.py": "5d02c2da3a1360c9a1d9ab68f817464121ed1ff2d7dfe068131a71367bd10b4f",
    "fixed_pair59.py": "1afa475b719f7a18c1e57740c5dd30cc003cd179124a48ac53e524effa93e725",
    "fixed_pair69.py": "0ad54c1cac8ce079e4b306af4371e84f082c1d5011bbe4e0e89d7a6eca320726",
    "cover.py": "7ae20868c341a221dd48ed0597c3d8b7629ec8d05880d2fcd4a67327bcb39f85",
}
GENERATORS = {53: "fixed_pair.py", 59: "fixed_pair59.py", 69: "fixed_pair69.py"}
# Rows after restriction, after deletion, visits, retained supports.
COUNTS = {
    53: {2: (33502, 5706, 134910, 4), 3: (33502, 5706, 248689, 10),
         4: (33544, 6104, 717460, 27)},
    59: {4: (49908, 9336, 695091, 30)},
    69: {4: (87465, 18682, 1932160, 42)},
}
PATTERNS = {
    53: {6: 12, 10: 2, 12: 11, 18: 2},
    59: {6: 12, 10: 2, 12: 11, 18: 5},
    69: {6: 12, 10: 2, 12: 15, 15: 2, 18: 7, 24: 2, 30: 2},
}


def verify_sources(folder):
    for name, digest in PINS.items():
        path = folder / name
        assert path.is_file() and not path.is_symlink(), name
        raw = path.read_bytes()
        assert sha256(raw).hexdigest() == digest, name
        compile(raw, name, "exec")
    # Only the command-line driver changes in the three historical files.
    cores = {(folder / name).read_bytes().split(b"def main():", 1)[0]
             for name in GENERATORS.values()}
    assert len(cores) == 1


def load_sources(folder):
    modules = {}
    for name in PINS:
        mod = SimpleNamespace(**run_path(str(folder / name)))
        needed = ("constants",) if name == "cover.py" else (
            "ap", "ref_ap", "bits", "generate", "prune", "check", "stars")
        assert all(callable(getattr(mod, attr)) for attr in needed), name
        modules[name] = mod
    return modules


def price4(limit, gap, left, right):
    a, d = sorted((left, right))
    price = 0
    if gap == 6:
        price = sum(((a >= 3 and d >= 6) or d >= 12, a >= 3 and d >= 12, a >= 12))
    if gap == 10:
        price = int(a >= 20)
    if gap == 12:
        price = sum(((a >= 6 and d >= 12) or d >= 24, a >= 6 and d >= 24))
    if gap == 18:
        price = int((a >= 9 and d >= 18) or (limit >= 59 and d >= 36))
    if limit == 69:
        price += int({12: a >= 24, 15: a >= 15 and d >= 30,
                      18: a >= 9 and d >= 36, 24: a >= 12 and d >= 24,
                      30: d >= 30}.get(gap, False))
    return price


def short_rules(B, gap):
    assert B in (2, 3)
    if gap not in (6, 12):
        return set()
    forms = [((-12, -6, 0, 2, 3, 4, 6, 9, 12), B - 1)]
    if B == 3:
        forms.extend([((-6, 0, 2, 3, 4, 6, 12), 1),
                      ((-12, -6, 0, 2, 3, 4, 6, 9), 1)])
    scale = gap // 6
    pairs = set()
    for points, price in forms:
        pairs.add((tuple(scale * x for x in points), price))
        pairs.add((tuple(gap - scale * x for x in reversed(points)), price))
    return pairs


def enumerate_rules(limit, fp):
    for x in range(1, 1 << 16):
        assert fp.ap(x) == fp.ref_ap(x)
    totals = {B: (0, 0, 0, 0) for B in COUNTS[limit]}
    rules = {B: {} for B in totals}
    for gap in range(1, limit):
        generated = fp.generate(limit, gap, [(B, 2) for B in totals])
        for B in totals:
            candidates = generated[B, 2]
            remaining = fp.prune(limit, gap, candidates)
            visits, entries = fp.check(limit, gap, B, 2, remaining)
            counts = len(candidates), len(remaining), visits, len(entries)
            totals[B] = tuple(a + b for a, b in zip(totals[B], counts))
            pairs = {(tuple(i + 1 - limit for i in fp.bits(mask)), price)
                     for mask, price in entries.items()}
            assert len(pairs) == len(entries)
            if B < 4:
                assert pairs == short_rules(B, gap), (B, gap, pairs)
            if pairs:
                rules[B][gap] = sorted(pairs)
    assert totals == COUNTS[limit], totals
    assert {g: len(p) for g, p in rules[4].items()} == PATTERNS[limit]
    print("Checked counts", limit, totals, flush=True)
    return rules


def check_translations(limit, pairs):
    count = triangular = widened = 0
    changed = set()
    previous = {53: 53, 59: 53, 69: 59}[limit]
    for gap, entries in pairs.items():
        for support, value in entries:
            assert tuple(sorted(set(support))) == support and value > 0
            assert 0 in support and gap in support
            span = max(support) - min(support)
            assert span < limit
            triangular += comb(limit + 1 - span, 2)
            for n in range(span + 1, limit + 1):
                for x in range(-min(support), n - max(support)):
                    right = n - 1 - x - gap
                    assert min(x, right) >= 0
                    assert price4(limit, gap, x, right) >= value, (gap, support, value, n, x)
                    if price4(previous, gap, x, right) < value:
                        changed.add((gap, support, value))
                        widened += 1
                    count += 1
    assert triangular == count == {53: 7413, 59: 11223, 69: 20465}[limit], count
    assert widened == {53: 0, 59: 30, 69: 447}[limit], widened
    if limit == 59:
        assert changed == {(18, (-36, -18, 0, 6, 9, 12, 18), 1),
                           (18, (0, 6, 9, 12, 18, 36, 54), 1)}
    print("Checked placements", limit, count, "requiring a larger price", widened, flush=True)


def check_stars(fp, rules):
    jumps = {2: (25, 49), 3: (19, 25, 37, 49), 4: (16, 22, 25, 31, 37)}
    for B, increases in jumps.items():
        for n in range(1, 54):
            expected = sum(n >= j for j in increases)
            assert fp.stars(n, rules[B], 6) == expected, (B, n)
            if B == 3 and 31 <= n <= 49:
                assert fp.stars(n, rules[B], 8) == expected, (B, n, 8)
                assert expected <= 2 + int(n >= 37) + int(n >= 49)
    print("Checked all star breakpoints through 53", flush=True)


def check_cover(limit, cover):
    costs = [0]
    for k, records, charge in zip(range(2, 7), (1, 2, 8, 54, 581), (0, 2, 3, 6, 8)):
        output = StringIO()
        with redirect_stdout(output):
            result = cover.constants(limit, k)
        assert result == (charge, charge), (limit, k, result)
        assert output.getvalue().splitlines()[0] == f"{k} {records}", (limit, k)
        costs.append(result[1])
    for old_size in range(6, 9):
        costs.append(costs[-1] + old_size)
    assert costs == [0, 0, 2, 3, 6, 8, 14, 21, 29]
    print("Checked list prices through six and extension bounds through nine", flush=True)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("limit", choices=("53", "59", "69", "preflight"))
    choice = parser.parse_args().limit
    folder = Path(__file__).resolve().parent / "pairproof"
    verify_sources(folder)
    modules = load_sources(folder)
    if choice == "preflight":
        print("Source pins and imports verified. No table was calculated.")
        return
    limit = int(choice)
    fp = modules[GENERATORS[limit]]
    rules = enumerate_rules(limit, fp)
    check_translations(limit, rules[4])
    if limit == 53:
        check_stars(fp, rules)
    check_cover(limit, modules["cover.py"])
    print("PASS anchored and list prices", limit)


if __name__ == "__main__":
    main()
