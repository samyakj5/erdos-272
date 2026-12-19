"""Locate the k >= 7 comparisons of section 6 in the saved numerical outputs.

Use python3 -ISB examples/geometry_cases.py [--case N K H J]. No solver runs.
The paper must justify the reductions and the bounds within each listed range.
"""
from __future__ import annotations

import argparse
import ast
from collections import Counter
from math import comb
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
CHECK = runpy.run_path(str(HERE / "compare_numerical_ci.py"))
TOOLS = CHECK["TOOLS"]
load, sha, require, add, text = (CHECK[name] for name in ("load", "sha", "require", "add", "text"))
SELECTED = HERE.parent / "buildkits/upper150/independent/assembled150/review/band150/selected.log"
SELECTED_HASH = "0ac4a8409a7209bce5d68a306ff129ff0e4edbcf5c460b28df84c99638a0c822"


def published_geometry():
    path = TOOLS["FOLDER"] / "geometry.zip"
    record = load(path.with_suffix(".json").read_bytes())
    TOOLS["verify"]("geometry", record)
    TOOLS["verify_bundle"](path, record)
    pieces = CHECK["packets"]("geometry", record, path)
    report = pieces.pop("geometry-report")
    CHECK["geometry"](pieces, report, record["audit_lines"])
    return report


def route(n, k, h):
    """Priority order for the k >= 7 implication, before inspecting any log."""
    require(22 <= n <= 299 and 7 <= k <= h <= 1 + n // 2, "Outside the k >= 7 range")
    height = 11 if n <= 149 else 12 if n <= 209 else 13 if n <= 257 else 16
    if h >= height:
        return "height proposition"
    # These thresholds use the two common points of all sets of size below k.
    if n <= 41:
        return "fixed pair at 7"
    if n <= 65 and k >= 8:
        return "fixed pair at 8"
    if n <= 90 and k >= 9:
        return "fixed pair at 9"
    # The earlier thresholds leave only k = 7 on these boards.
    if (n <= 50 and h >= 8) or (n <= 59 and h >= 9):
        return "one anchor"
    if n < 150:
        return "core" if k <= 8 else "nine"
    if (n <= 168 and h == 11 and k >= 8) or (169 <= n <= 186 and k == h == 11):
        return "separate at 11"
    if 210 <= n <= 257 and k == h == 12:
        return "separate at 12"
    if n <= 257:
        return "early"
    if k == 15:
        return "fixed pair at 15"
    return "late"


def middle(report):
    rows = {"core": {}, "nine": {}}
    for name in sorted(report):
        section = name.split("-")[0]
        if section not in rows:
            continue
        for line, record in enumerate(text(report, name)[:-1], 1):
            status, idx, board, size, codes, boxes = record.split()
            require(status == "PASS" and int(boxes) >= 0, record)
            for code in codes.split(","):
                h, j = divmod(int(code), 10)
                add(rows[section], (int(board), int(size), h, j), f"{name}:{line}  call {idx}")
    return rows


# The original row list is zero-based in the command and one-based in the output.
EARLY = re.compile(
    r"Recomputed (\d+) (\w+) (?:Slender|Thin)\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), "
    r"H=(\d+), V=(\d+), through=False, branch=([12]), pair=(False|True)\) (\d+)")
LATE = re.compile(
    r"Joint\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), H=(\d+), V=(\d+), "
    r"through=False, branch=([12])\) (\d+) None [\d.]+")


def early(lines, command, selected):
    require(command[:2] == ["recheck.py", "--group"], command)
    ids = command[2:-1] if command[-1] == "--boost" else command[2:]
    pos = 0
    for i in map(int, ids):
        _, a, b, k, h, t, j, boxes = selected[i].split()
        a, b, k, h, t, j, boxes = map(int, (a, b, k, h, t, j, boxes))
        row = lines[pos]
        first = pos + 1
        pos += 1
        if row.startswith("PASS "):
            # Walk and corridor have one board and one labelled case.
            require(k == h == t == 10 and j == 1 and a == b
                    and row.startswith(f"PASS {a} {boxes} ") and row.endswith(" None")
                    and lines[pos].startswith(f"Sweep {a} {a} 0 {boxes} "), row)
            pos += 1
        else:
            match = EARLY.fullmatch(row)
            require(match and int(match[1]) == i + 1 and int(match[11]) == boxes
                    and tuple(map(int, match.groups()[2:9])) == (a, b, k, k, h, t, min(j, 2))
                    and (match[10] == "True") == (j == 3), row)
        yield first, a, b, k, h, t, j, boxes
    require(pos == len(lines), "Extra output in early group")


def late(lines):
    for line, row in enumerate(lines, 1):
        m = LATE.fullmatch(row)
        if m:
            a, b, k, u, h, t, j, boxes = map(int, m.groups())
            require(k == u, row)
            yield line, a, b, k, h, t, j, boxes
            continue
        require(row.startswith(("Trial ", "Verified ", "Checked ")), row)


def upper(report):
    require(sha(SELECTED.read_bytes()) == SELECTED_HASH, "Changed early ranges")
    selected = SELECTED.read_text().splitlines()
    require(len(selected) == 2896, "Early ranges")
    rows = {"early": {}, "late": {}}
    for path, body in sorted(report.items()):
        if not path.startswith("upper/") or not path.endswith(".json"):
            continue
        key, command, _, pin, total = load(body)
        name = f"upper/{key}.log"
        require(sha(report[name]) == pin and path == f"upper/{key}.json", name)
        lines = text(report, name)
        part = "early" if key.startswith("L") else "late"
        ranges = early(lines, command, selected) if part == "early" else late(lines)
        count = 0
        for line, a, b, k, h, t, j, boxes in ranges:
            require(a <= b and k <= h <= t and j in (1, 2, 3), name)
            count += boxes
            if k >= 7:
                for n in range(a, b + 1):
                    for v in range(h, t + 1):
                        add(rows[part], (n, k, v, j), f"{name}:{line}")
        require(count == total, "Box count " + key)
    return rows


def supplements(report, core):
    extra = {}
    boxes = 0
    for line, row in enumerate(text(report, "mixed.txt"), 1):
        if row.startswith("COMMON5 PASS "):
            _, _, n, k, h, j, number, stats = row.split(maxsplit=7)
            key = tuple(map(int, (n, k, h, j)))
            require(key in core and core[key].endswith(" call " + number), row)
            add(extra, key, f"mixed.txt:{line}")
            boxes += ast.literal_eval(stats)["boxes"]
    require(set(extra) == {(n, 8, 8, 1) for n in (*range(66, 104), 105, 106, 109)}
            and boxes == 20599, "Common-five supplement")
    return extra


def compare(rows):
    # At 258 and above a single joint test is used for alternatives 2 and 3.
    seen = {k: set() for k in ('core', 'nine', 'early', 'late')}
    require(set(rows) == set(seen), 'Missing or unexpected calculation')
    counts = Counter()
    for n in range(22, 300):
        for h in range(7, 2 + n // 2):
            for k in range(7, h + 1):
                key = route(n, k, h)
                counts[key] += 1
                if key in seen:
                    for j in range(1, 3 if key == "late" else 4):
                        seen[key].add((n, k, h, j))
    for key in rows:
        expected = seen[key]
        actual = set(rows[key])
        require(actual == expected, (key, "missing", sorted(expected - actual)[:3],
                                     "extra", sorted(actual - expected)[:3]))
    require({k: len(v) for k, v in rows.items()} ==
            dict(core=1917, nine=531, early=5298, late=3696), "Census")
    require(sum(counts.values()) == 2 * (comb(146, 3) - comb(7, 3)) == 1016090, "Board census")
    require(counts == {"height proposition": 1011012, "fixed pair at 7": 200, "fixed pair at 8": 144,
                       "fixed pair at 9": 75, "fixed pair at 15": 42, "one anchor": 45,
                       "separate at 11": 94, "separate at 12": 48,
                       "core": 639, "nine": 177, "early": 1766, "late": 1848}, "Range counts")
    return counts


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--case", type=int, nargs=4, metavar=("N", "K", "H", "J"))
    args = p.parse_args()
    if args.case:
        n, k, h, j = args.case
        if not (22 <= n <= 299 and 7 <= k <= h <= 1 + n // 2 and 1 <= j <= 3):
            p.error("Expected 22 <= n <= 299, 7 <= k <= h <= 1 + floor(n/2), j = 1, 2 or 3")
    report = published_geometry()
    rows = {**middle(report), **upper(report)}
    extra = supplements(report, rows["core"])
    counts = compare(rows)
    print("Tested", sum(counts.values()), "triples (n,k,h) with k >= 7.")
    for label in sorted(counts):
        detail = f"  {len(rows[label]):5d} geometry codes" if label in rows else ""
        print(f"{label:20s} {counts[label]:7d} triples{detail}")
    print("Matched 11,442 distinct geometry codes plus 41 supporting results.")
    print("This checks routing and printed indices. The bounds for the routes require the paper.")
    if args.case:
        part = route(n, k, h)
        print("Case", n, k, h, j, "uses", part)
        if part in rows:
            index = (n, k, h, min(j, 2) if part == "late" else j)
            print("In geometry-report", rows[part][index])
            if index in extra:
                print("Also check", extra[index])


if __name__ == "__main__":
    main()
