"""Reproduce specific displayed quantities alongside the full replay.

Use python3 -ISBu examples/tables.py from the checkout. This checks the
locations and values in the text in addition to the signs of the margins.
"""
import ast
from pathlib import Path
import subprocess
import sys

if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode):
    raise SystemExit("Use python3 -ISBu examples/tables.py")

BASE = Path(__file__).resolve().parents[1] / "buildkits/middleCore"
ALG = BASE / "agents/algebra"
STRUCT = BASE / "agents/structure"


def lines(cwd, *cmd):
    return subprocess.check_output(
        [sys.executable, "-ISBu", *map(str, cmd)], cwd=cwd, text=True
    ).splitlines()


def margins(k, ranges, tails):
    last = ranges[-1][0]
    out = lines(ALG, f"check42/castle{k}.py", 22, last)
    rows = [tuple(map(int, s.split()[1:6])) for s in out if s.startswith("PASS ")]
    assert out[-1].split()[:3] == ["CHECKED", str(last - 21), "0"]
    assert [r[0] for r in rows] == list(range(22, last + 1))
    assert [tuple(map(int, s.split()[1:])) for s in out if s.startswith("tail ")] == tails
    first = 22
    for stop, value, board, u, v in ranges:
        region = [(g, n, c, p) for n, g, _, c, p in rows if first <= n <= stop]
        assert min(x[0] for x in region) == value > 0
        assert (value, board, u, v) in region
        print("minimum", k, first, stop, value, "attained at", board, u, v)
        first = stop + 1


def one_sided(first, last):
    # Select the same implementation as in each band of the printed proof.
    lib = ALG / f"check{first}" if first < 70 else ALG
    sys.path[:0] = list(map(str, [lib, ALG, BASE / "independent/next279/algebra"]))
    import trellis
    import towline

    assert Path(towline.__file__).resolve() == lib / "towline.py"
    assert Path(trellis.__file__).resolve() == ALG / "trellis.py"
    for n in range(first, last + 1):
        t = trellis.direct(n, 2, 7, 10)
        loc = towline.direct(n, 2, 7, 10)
        for s in range(2, 6):
            assert t[s] <= loc[s], (n, s, t[s], loc[s])
    print("one-sided comparison", first, last, 4 * (last - first + 1))


def nine():
    out = lines(STRUCT, "repeat9.py")
    row, = (s for s in out if s.startswith("7 2 "))
    assert row.split("] ", 1)[1].startswith("9 ")
    pairs = ast.literal_eval(row[row.index("[("):])
    reps = [(30, (-1, 9)), (31, (-3, -1)), (36, (-2, 10)),
            (36, (3.5, 4.5)), (37, (-3, 9)), (37, (2.5, 3.5))]
    expected = set(reps) | {(v, (8 - y, 8 - x)) for v, (x, y) in reps}
    assert len(expected) == 9 and sorted(pairs) == sorted(expected)
    print("nine pairs with their costs at (7, 2, 38)")


def main():
    common = [(12, 9, 36, 20, 60), (12, 10, 18, 31, 62), (13, 10, 36, 26, 78),
              (13, 11, 24, 34, 68), (14, 12, 20, 45, 90), (15, 12, 42, 45, 135),
              (15, 13, 30, 50, 100), (15, 14, 6, 57, 57)]
    margins(12, [(29, 8089, 22, 9, 9), (39, 13704, 30, 13, 13),
                 (49, 18326, 49, 0, 24), (59, 15000, 59, 0, 30),
                 (70, 7742, 70, 0, 35), (76, 1650, 76, 0, 39)],
            common[:4] + [(14, 11, 50, 34, 102)] + common[4:])
    margins(11, [(39, 6487, 22, 9, 9), (49, 10804, 49, 0, 24),
                 (59, 7459, 59, 0, 30), (68, 46, 68, 4, 34)],
            [(11, 8, 28, 13, 39), (11, 9, 16, 22, 44)] + common)
    row = lines(ALG, "check42/castle69.py", 69)[-1].split()
    assert row[:9] == "PASS 69 125 5 34 0 53256 17547 35584".split()
    for a, b in [(42, 59), (60, 69), (70, 79)]:
        # Separate interpreters keep the three import paths independent.
        subprocess.run([sys.executable, "-ISBu", __file__, str(a), str(b)], check=True)
    nine()
    print("PASS 10 minima, 19 tail rows, 69-point calculation, 152 inequalities, 9 label pairs")


if __name__ == "__main__":
    if len(sys.argv) == 1:
        main()
    elif len(sys.argv) == 3 and tuple(sys.argv[1:]) in {
        ("42", "59"), ("60", "69"), ("70", "79")
    }:
        one_sided(*map(int, sys.argv[1:]))
    else:
        raise SystemExit("Use python3 -ISBu examples/tables.py")
