"""Reproduce the separate common-five comparisons for the first k=h=8 alternative."""
import ast
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
KIT = HERE.parent / "middleCore"
MANIFEST = "8bc4ce3636876e903368630810de7701753793410bf22fd19b11e235b5f6df33"
DRIVER = "c1bd5ac0288292cf9a1cc57f1fc176e6d9151b3850c28f310d349ddb47e071a7"
PLAN = "agents/algebra/check42/coreplan.txt"
RECORDS = "760ed7d667ba06166fc06e5af42a7db78688257acbdcabd6fa7971c131795f95"
BOARDS = (*range(66, 104), 105, 106, 109)
COUNTS = dict(boxes=20599, descent=14785, spacing=2480, split=2887,
              cover=324, common5=91, parity=31, empty=1)
NOTE = re.compile(
    r"(?:Size \d+ core \d+ supports \d+ completions checked \d+ \d+"
    r"|After larger-fringe exceptions \d+|After one-label exceptions \d+ span \d+"
    r"|Two-label exceptions \d+)\n"
)


def require(cond, detail):
    if not cond:
        raise RuntimeError(detail)


def pinned(path, digest):
    require(path.is_file() and path.resolve(strict=True) == path,
            f"missing regular source or unexpected link: {path.name}")
    data = path.read_bytes()
    require(sha256(data).hexdigest() == digest, f"source mismatch: {path.name}")
    return data


def materialize(root):
    """Only pinned Python and the selector plan may enter the import tree."""
    listing = pinned(KIT / "SHA256SUMS", MANIFEST).decode("ascii")
    dest = root / "middleCore"
    for line in listing.splitlines():
        digest, name = line.split("  ", 1)
        rel = Path(name)
        require(not rel.is_absolute() and ".." not in rel.parts, "invalid source path")
        if name != PLAN and not (name.startswith(("agents/", "independent/"))
                                 and name.endswith(".py")):
            continue
        data = pinned(KIT / rel, digest)
        path = dest / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("xb") as out:
            out.write(data)
    driver = root / "common5.py"
    driver.write_bytes(pinned(HERE / driver.name, DRIVER))
    return dest, driver


def select(plan):
    rows = {}
    for index, row in enumerate(plan.read_text(encoding="ascii").splitlines(), 1):
        n, k, codes, program, *_ = row.split()
        if k != "8" or "81" not in codes.split(",") or int(n) not in BOARDS:
            continue
        n = int(n)
        folder = 80 if n >= 80 else 70 if n >= 70 else 60
        require(n not in rows and re.fullmatch(fr"check{folder}/[a-zA-Z0-9_]+run\.py", program),
                f"unexpected selector at plan line {index}")
        rows[n] = index
    require(len(rows) == 41 and set(rows) == set(BOARDS), "incomplete selector domain")
    return rows


def prove_one(alg, driver, n, index):
    child = subprocess.run([sys.executable, "-IBu", str(driver), str(n), "--plain"],
                           cwd=alg, stdin=subprocess.DEVNULL, capture_output=True)
    if child.returncode != 0 or child.stderr:
        sys.stderr.buffer.write(child.stderr)
        sys.stderr.buffer.write(child.stdout[-2000:])
        raise RuntimeError(f"board {n}: unexpected stderr or exit {child.returncode}")
    lines = child.stdout.decode("ascii").splitlines(keepends=True)
    require(lines and all(NOTE.fullmatch(s) for s in lines[:-1]),
            f"board {n}: missing result or unexpected output")
    prefix = f"COMMON5 PASS {n} 8 8 1 {index} "
    require(lines[-1].startswith(prefix), f"board {n}: wrong terminal cell")
    text = lines[-1][len(prefix):]
    stats = ast.literal_eval(text)
    require(type(stats) is dict and repr(stats) + "\n" == text and stats.keys() <= COUNTS.keys(),
            f"board {n}: malformed statistics")
    require(all(type(v) is int and v >= 0 for v in stats.values())
            and 0 < stats.get("boxes", 0) <= 500000
            and sum(stats.values()) == 2 * stats["boxes"],
            f"board {n}: inconsistent counters")
    return stats


def group(n):
    # Fixed reference-record labels for the checksum, independent of run order.
    if n in (66, 82, 109):
        return "commonA"
    if n < 80:
        return "commonB"
    return "commonC" if n < 93 else "commonD"


def main():
    require(len(sys.argv) == 1 and __debug__ and sys.flags.isolated
            and sys.flags.dont_write_bytecode, "use python3 -IBu mixed/replay.py")
    require(sys.platform == "linux" and sys.implementation.name == "cpython"
            and sys.version_info >= (3, 11) and sys.maxsize > 2**32,
            "use 64-bit Linux with CPython 3.11 or later")
    results, total = {}, Counter()
    with TemporaryDirectory(prefix="common5-") as tmp:
        dest, driver = materialize(Path(tmp).resolve())
        rows = select(dest / PLAN)
        for n in BOARDS:
            stats = prove_one(dest / "agents/algebra", driver, n, rows[n])
            total.update(stats)
            results[n] = [group(n), rows[n], stats]
            print(f"COMMON5 PASS {n} 8 8 1 {rows[n]} {stats}", flush=True)
    require(set(results) == set(BOARDS) and dict(total) == COUNTS, "unexpected aggregate")
    digest = sha256(json.dumps(results, sort_keys=True, separators=(",", ":")).encode("ascii")).hexdigest()
    require(digest == RECORDS, "per-board counts differ from the reference")
    print("COMMON5 RECORDS", digest)
    print("COMMON5 COMPLETE 41 boards 20599 boxes")


if __name__ == "__main__":
    main()

