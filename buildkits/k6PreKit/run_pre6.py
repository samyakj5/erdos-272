"""Install beside audit.py in k6PreKit. Run once with python3 -IBu run_pre6.py."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import os
import runpy
import subprocess
import sys

if not (__debug__ and sys.version_info >= (3, 11) and sys.flags.isolated
        and sys.dont_write_bytecode and len(sys.argv) == 1):
    raise SystemExit("Use python3 -IBu run_pre6.py with assertions enabled")
root = Path(__file__).resolve().parent
sys.path.insert(0, str(root))
import audit

files = audit.verify_hashes()
out = root / "fresh"
python = [sys.executable, "-IBu"]
san = ["-fsanitize=undefined", "-fno-sanitize-recover=all"]
env = dict(os.environ, CXX="c++", CHECKFLAGS=" ".join(san), TMPDIR=str(out))


def call(command, log=None, merge=False):
    options = dict(check=True, cwd=root, env=env)
    if log is None:
        subprocess.run(command, **options)
    else:
        with (out / log).open("xb") as stream:
            subprocess.run(command, stdout=stream,
                           stderr=subprocess.STDOUT if merge else None, **options)


def normalized(path):
    return [s.rsplit(None, 1)[0] if s.startswith(("trial ", "PASS ")) else s
            for s in path.read_text().splitlines()]


def main():
    jobs = [("short", n, p) for n, p in audit.keys(31, 34)]
    jobs += [("split", n, p) for n, p in audit.keys(35, 53)]
    assert len(jobs) == len(set(jobs)) == 489
    for kind, n, p in jobs:
        assert f"receipts/{kind}/{n}_{p}.log" in files
    for directory in ("short6", "six", "rank"):
        assert not list((root / directory).glob("*.so")), "Use a fresh source copy"
    out.mkdir()
    for name in ("short", "split"):
        (out / name).mkdir()
    for name in ("tariffs.py", "deficits.py"):
        call(python + [files[name]])
    for script, name in (("replay", "rank"), ("independent", "direct")):
        call(["bash", files[f"rank/{script}.sh"]], name + ".log", True)
        assert (out / (name + ".log")).read_bytes() == files[f"receipts/{name}.log"].read_bytes()
    call(python + [files["rank/checklogs.py"], out / "rank.log", out / "direct.log"])
    cells = {}
    for row in (out / "rank.log").read_text().splitlines():
        if row.startswith("tested "):
            _, n, p, _, rectangles, _, flows = row.split()
            key = int(n), int(p)
            assert key not in cells
            cells[key] = int(rectangles), int(flows)
    assert set(cells) == set(audit.keys(35, 53))
    assert sum(v for v, _ in cells.values()) == 583
    assert sum((v + 1) // 2 for v, _ in cells.values()) == 503
    assert {k:f for k, (_, f) in cells.items() if f} == {(53, 26):46, (53, 25):18, (53, 24):11}
    call(["c++", "-O3", "-std=c++17", *san, files["rank/shape_check.cpp"], "-o", out / "shape"])
    call([out / "shape"], "shapes.txt")
    shapes = out / "shapes.txt"
    assert sha256(shapes.read_bytes()).hexdigest() == "e4da6b29e6cd5939e08608e75b1c5b5c5398bcee9c12170d6dc08bb8663c7717"
    for folder in ("short6", "six"):
        call(["sh", files[folder + "/build.sh"]])
    call(python + [files["triple.py"], shapes])
    for index, (kind, n, p) in enumerate(jobs, 1):
        name = f"{kind}/{n}_{p}.log"
        print("Computing", index, "of", len(jobs), name)
        args = ([files["short6/cedrus.py"], f"{n}:{p}:1:0:26000000"] if kind == "short"
                else [files["six/verify.py"], f"{n}:10:{p}"])
        call(python + args, name)
        assert normalized(out / name) == normalized(files["receipts/" + name]), name
    call(python + [files["checkshort6.py"], out / "short"])
    parts = runpy.run_path(str(files["six/project487.py"]))["parts"]
    for lo, hi, expected in audit.BANDS:
        totals = Counter()
        tasks = audit.keys(lo, hi)
        for n, p in tasks:
            totals.update(audit.split(out / f"split/{n}_{p}.log", n, p, parts))
        observed = (len(tasks), totals["trials"], totals["cover"], totals["wing"],
                    totals["flare2"] + totals["flare3"], totals["flareok"], totals["crt"])
        assert observed == expected
        print("Short or split", lo, hi, observed)
    assert audit.verify_hashes() == files
    print("PASS 66 common-pair pivots, 423 rank pivots, 423 short-or-split pivots")


if __name__ == "__main__":
    main()
