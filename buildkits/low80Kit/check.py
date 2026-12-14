"""Independent targets and exact per-case correspondence for the window calculation."""
import argparse
import ast
from functools import lru_cache
from hashlib import sha256
from math import comb, isfinite
from pathlib import Path
import runpy

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled")

ROOT = Path(__file__).resolve().parent
DRIVER = "appendix/agents/algebra/check42/low80.py"
INDEX = "index/apx-replay.tsv"
BOARDS = range(80, 150)
BANDS = ((80, 91, 396, 432053), (92, 119, 924, 224739), (120, 149, 990, 13090))
REASONS = {"descent", "split", "parity", "field", "reserve", "holes", "mixed",
           "mix", "combined", "deficit", "located"}


def inventory():
    files = {}
    for line in (ROOT / "SHA256SUMS").read_text(encoding="ascii").splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        assert name not in files and path.resolve(strict=True) == path
        assert path.is_relative_to(ROOT) and ".." not in Path(name).parts
        assert path.is_file() and sha256(path.read_bytes()).hexdigest() == digest, name
        files[name] = path
    assert {"check.py", "replay.py", DRIVER, INDEX, "records.txt"} <= files.keys()
    return files


def keys(n):
    return [(n, k, h, j) for k in (5, 6) for h in range(k, 11) for j in (1, 2, 3)]


@lru_cache(None)
def through(g, v, i):
    """Enumerate starts covering two centered indices, equal when v is zero."""
    x = (g - 1 - v) // 2
    assert 0 <= x <= x + v < g
    count = sum(a <= x and x + v < a + i for a in range(g - i + 1))
    assert count == max(0, min(i - v, g - i + 1))
    return count


@lru_cache(None)
def first(n, k):
    return n - 1 + max(
        sum(through(1 + (n - 1) // b, u // b, i)
            for b in range(2, u + 1) if u % b == 0 for i in range(3, k))
        for u in range(1, n))


@lru_cache(None)
def regular(n, lower):
    return sum(through(1 + (n - 1) // b, 0, i)
               for b in range(2, n) for i in range(lower, 2 + (n - 1) // b))


def threshold(n, k, h, j):
    if j == 1:
        p = first(n, k)
    elif j == 3:
        p = n
    elif h == k:
        p = min(n, 1 + k * (k - 1))
    else:
        p = min(h, (n - 1) // (k - 1))
    total = comb(n, 2) + (n + 3) // 4
    return 4 * (total - p - regular(n, k + (j != 1)) - (n + 1)**2 // 4) - 1


def histogram(string):
    node = ast.parse(string, mode="eval").body
    assert isinstance(node, ast.Dict)
    data = ast.literal_eval(node)
    assert len(node.keys) == len(data) and all(type(v) is int and v >= 0 for v in data.values())
    assert {"boxes", "checked4"} <= data.keys() <= REASONS | {"boxes", "checked4"}
    assert data["boxes"] > 0 and data["boxes"] == sum(data.get(k, 0) for k in REASONS)
    return data


def parse_board(n, lines, fresh):
    expected = keys(n)
    assert len(lines) == len(expected) + 1 == 34, n
    data = {}
    for key, line in zip(expected, lines[:-1], strict=True):
        parts = line.split(" ", 8 if fresh else 7)
        assert parts[:6] == ["PASS", *map(str, key), "window"], key
        if fresh:
            assert len(parts) == 9 and isfinite(float(parts[7])) and float(parts[7]) >= 0, key
        else:
            assert len(parts) == 8, key
        d = histogram(parts[-1])
        assert str(d["boxes"]) == parts[6] and d["checked4"] == threshold(*key), key
        data[key] = d
    total = sum(d["boxes"] for d in data.values())
    assert lines[-1] == f"Sweep {n} window 33 33 {total} []", n
    return data


def check(files, fresh=None):
    # Loading the driver alone imports no project solver or native module.
    worker = runpy.run_path(str(files[DRIVER]))
    index = files[INDEX].read_text(encoding="ascii").splitlines()
    records = files["records.txt"].read_text(encoding="ascii").splitlines()
    assert len(records) == len(BOARDS) * 34
    if fresh is not None:
        assert {p.name for p in fresh.iterdir()} == {f"{n}.log" for n in BOARDS}
    rows = {}
    expected_index = []
    for i, n in enumerate(BOARDS):
        assert worker["domain"](n) == keys(n)
        actual = parse_board(n, records[34*i:34*(i+1)], False)
        if fresh is not None:
            lines = (fresh / f"{n}.log").read_text(encoding="ascii").splitlines()
            replay = parse_board(n, lines, True)
            for key, d in actual.items():
                assert replay[key] == d, (key, d, replay[key])
        for key, d in actual.items():
            assert key not in rows and worker["target4"](*key, "window") == d["checked4"], key
            rows[key] = d["boxes"]
            expected_index.append(" ".join(map(str, (*key, "window", d["boxes"]))))
    for lo, hi, size, boxes in BANDS:
        counts = [v for key, v in rows.items() if lo <= key[0] <= hi]
        assert len(counts) == size and sum(counts) == boxes
        expected_index.append(f"Range {lo} {hi} {size} {boxes}")
    assert len(rows) == 2310 and sum(rows.values()) == 669882
    expected_index += ["Methods {'window': 2310}",
                       "Accepted 2310 of 2310 boxes 669882 unresolved 0"]
    assert index == expected_index, "Mismatch against archived per-case index"
    print("PASS", "replay" if fresh is not None else "records",
          "70 boards, 770 triples, 2310 alternatives, 669882 boxes, 0 unresolved")


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--fresh", type=Path, help="Directory of 70 raw per-board logs")
    check(inventory(), parser.parse_args().fresh)
