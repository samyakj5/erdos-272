"""Extra domain predicates on a new highV2 replay, after linux-check.sh."""
from hashlib import sha256
from pathlib import Path
import runpy
import sys

if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode and
        sys.flags.no_site and sys.version_info >= (3, 11) and len(sys.argv) == 3):
    raise SystemExit("Use python3 -ISB high_guard.py highV2 NEW_OUTPUT")
kit = Path(sys.argv[1]).resolve(strict=True)
out = Path(sys.argv[2]).resolve(strict=True)
root = out / "results"
s = root / "agents/structure"
vault = root / "independent/vault119"


def pinned(path, expected):
    if (path.is_symlink() or not path.is_file() or
            sha256(path.read_bytes()).hexdigest() != expected):
        raise ValueError(f"Missing or changed file {path}")


manifest = kit / "EXPECTED.sha256"
pinned(manifest, "92b10d02999c77e4fa5fe64599f799bb500c987f683367e7e53359aadd149755")
for line in manifest.read_text("ascii").splitlines():
    digest, rel = line.split("  ")
    pinned(root / rel, digest)
assert (out / "stdout.log").read_text("utf-8").splitlines()[-1] == (
    "Matched all 83 generated files and completed the linkage checks.")
ledger = kit / "agents/structure/ledger79.py"
pinned(ledger, "533c24184576a785aafa58c29119c187ef908cb9406b183571c5943a71656d19")
api = runpy.run_path(str(ledger))
jobs, report, lines = api["jobs"], api["report"], api["lines"]

for name, full, relevant in [
    ("attic79", (6086, 5246), (2863, 2425)),
    ("hi79", (2058, 1828), (0, 0)),
    ("canal79", (51454, 10336), (51387, 10292)),
    ("summit79", (59754, 2), (59754, 2)),
]:
    work = jobs(s / (name + ".in"))
    residual = report(s / (name + ".res"), work, full)
    tested = sum(len(rows) for key, rows in work if key[2] >= 4)
    pending = [key for key in residual if key[2] >= 4]
    assert (tested, len(pending)) == relevant, name
    if name == "canal79":
        assert all(key[1] <= 20 for key in pending)
    if name == "summit79":
        assert all(key[1] <= 20 for key, _ in work)
assert not (s / "heron79.in").read_bytes()
assert jobs(s / "summit79a.in") == [((73, 11, 4, 16), [
    (326, 328, 70, 28925, 12407, 197, 0, 29),
    (340, 342, 69, 28822, 12671, 212, 0, 29)])]

failed = report(vault / "out2", jobs(vault / "in2"), (12401, 1305))
assert sorted(k for k in failed if k[0] >= 113) == [
    (113, 11, 6, None, d, d) for d in (945, 946, 947)]
for name in ("s80", "s81", "s84"):
    for row in lines(s / (name + ".res")):
        if row[0] == "fail":
            n, _, d, end = map(int, row[1:5])
            assert 80 <= n <= 89 and d == end < 1000 < (n + 1)**2 // 4 - 3
for name in ("fixA", "clearA", "clearB", "lateA", "lateB", "summit79", "summit79a"):
    totals, = (r for r in lines(s / (name + ".res")) if r[0] == "boxes")
    assert totals[4] == "iterations" and 0 <= int(totals[5]) < 33000000
print("Checked highV2 residual domains, restarts and iteration ceilings.")
