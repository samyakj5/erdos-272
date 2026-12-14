"""Install beside k5Kit, reedKit and porticoKit in a new writable release copy."""
import ast
from collections import Counter
import hashlib
import os
from pathlib import Path
import subprocess
import sys

base = Path(__file__).resolve().parent
port, reed, five = (base / s for s in ("porticoKit", "reedKit", "k5Kit"))
py = [sys.executable, "-IBu"]
manifests = {
    port: "89522e6ea3b2776d1ee167323159dba1ca09d9be75587e38a9ee61d3e9cff117",
    reed: "d5eb34271bfd7222508a067eed7097bfb586f87dc69ae92aa10a6154ab592bbf",
    five: "b3024848b4abed0170d4967f6182b76d69190aa6574ae5c79368a20642b9d1fc",
}


def check_inputs(kit):
    assert kit.is_dir() and not kit.is_symlink(), kit
    paths = list(kit.rglob("*"))
    assert not any(p.is_symlink() for p in paths)
    manifest = kit / "SHA256SUMS"
    assert hashlib.sha256(manifest.read_bytes()).hexdigest() == manifests[kit], kit
    needed = {manifest}
    for line in manifest.read_text(encoding="ascii").splitlines():
        pin, name = line.split("  ", 1)
        if kit == five and name.endswith(".log"):
            continue
        path = kit / name
        assert path.is_file() and hashlib.sha256(path.read_bytes()).hexdigest() == pin, name
        needed.add(path)
    assert needed == {p for p in paths if not p.is_dir()}, kit


def run(cwd, args, save=None):
    log = subprocess.check_output(args, cwd=cwd, env={"PATH": os.environ["PATH"], "LC_ALL": "C"})
    if save:
        with save.open("xb") as f:
            f.write(log)
    return log.decode("ascii").splitlines()


def portico():
    out = port / "replay"
    out.mkdir()
    run(port, ["c++", "-std=c++17", "-O3", "portico/window.cpp", "-o", "replay/window"])
    run(port, ["./replay/window"], out / "direct.log")
    run(port, py + ["portico/verify.py", "replay/direct.log"], out / "compare.log")
    assert run(port, py + ["check_labels.py"])[-1].startswith("PASS ")
    assert run(port, py + ["check_portico.py", "--rerun"], out / "sweeps.txt") == [
        "fullcastle 54 recomputed", "portico5 16 recomputed", "penthouse5 42 recomputed",
        "PASS correct domains and positive margins at the asserted thresholds."]
    run(port, py + ["portico/margins.py"], out / "locate.log")
    run(port, py + ["reserve.py"], out / "reserve.log")
    for name in ("direct.log", "compare.log", "locate.log", "reserve.log"):
        assert (out / name).read_bytes() == (port / "portico" / name).read_bytes(), name
    print("Portico 54 + 16 and Penthouse 42 passed", flush=True)


def five_rows():
    out = five / "new-run"
    report = run(five, py + ["ledger5.py", "--run", "new-run", "--penthouse",
                              "../porticoKit/portico/penthouse5.log"], five / "ledger-run.txt")
    assert "Verified the clipped pair table over 356 divisor ideals" in report
    assert "Penthouse 42 boundary tests" in report
    assert any(row.startswith("Distinct (n,h,type) strata by method ") for row in report)
    assert len(list((out / "results").glob("*/*.log"))) == 1106
    article = out / "article/receipts"
    files = list(article.glob("*/*.log"))
    assert Counter(p.parent.name for p in files) == {"A": 275, "B": 274, "D": 1, "L": 385}
    trials, margins = Counter(), {}
    for path in files:
        group = path.parent.name
        lines = path.read_text(encoding="ascii").splitlines()
        tag, n, h, p, rest = lines[-1].split(maxsplit=4)
        assert tag == "PASS" and path.stem == "_".join((n, h, p))
        stats = ast.literal_eval(rest.rsplit(maxsplit=1)[0])
        if group == "D":
            assert path.stem == "51_8_25"
            assert (stats["trials"], stats["direct"], stats["directstep"]) == (1020, 34, 1)
            group = "B"
        trials[group] += stats.get("trials", 0)
        margin = int(lines[0].split()[6])
        margins[group] = min(margins.get(group, margin), margin)
    assert trials == {"A": 18950, "B": 44890, "L": 157975}
    assert margins == {"A": 58, "B": 69, "L": 29}
    print("Size five passed 1106 + 935 inputs, D at 51 8 25", flush=True)


if __name__ == "__main__":
    if not __debug__ or sys.version_info < (3, 11) or len(sys.argv) != 1:
        raise SystemExit("Use python3 -IBu clean_five.py with Python 3.11 or newer")
    for kit in manifests:
        check_inputs(kit)
    for path in (port / "replay", five / "new-run", five / "ledger-run.txt", reed / "replay-run.txt",
                 five / "results", five / "article/receipts", reed / "fresh"):
        assert not path.exists(), path
    portico()
    result = run(reed, py + ["replay.py", "--replay", "fresh"], reed / "replay-run.txt")
    assert result[-1] == "Full numerical replay and independent exception check passed"
    print(result[-1], flush=True)
    five_rows()
    print("PASS Portico, Penthouse, weighted triples and size-five ledger")
