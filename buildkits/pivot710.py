"""Recompute the upper-pivot union from pinned sources only. Python 3.11+, Linux."""
import argparse
from collections import Counter
from hashlib import sha256
import importlib.util
import os
from pathlib import Path
import subprocess
import sys

if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
        and sys.version_info >= (3, 11)):
    raise SystemExit("Use python3 -ISBu with Python 3.11 or later, assertions enabled")

PINS = {
    "replay710": "251124b73eb2296ee9cb84876ca4b8448827b0ec7ce0419969d1f320493a76c3",
    "conditionalLedger": "5f633d7ac99e49cd43d6f1e0bc61e12d9089cbd928811bc30107bb32a35ea277",
    "conditional45Ledger": "b7e079a4b438378a2eb2fa4aea95485d5a3fb8bde8c1e99202582142bc84be72",
    "conditional9Ledger": "c27f9953e2d301bd295ce47c5dc019e34e3196ca41ac4489948a234646f308ff",
}
PYTHON = [sys.executable, "-ISBu", "-X", "faulthandler"]
BOTH = (46, 7, 8, 19, 6)
SIX = {(n, 7, 8, p, 6) for n, p in
       [(43, 18), (44, 20), (44, 21), (45, 19), (46, 19), (47, 20)]}


def sources(root, dst):
    """Use the first identical source for shared supplemental paths."""
    used, seen = set(), {}

    def read(rel, pin):
        src = root / rel
        assert src.is_file() and src.resolve(strict=True) == src, rel
        raw = src.read_bytes()
        assert sha256(raw).hexdigest() == pin, rel
        used.add(rel)
        return raw

    for kit, pin in PINS.items():
        main = kit == "replay710"
        manifest = kit + ("/SHA256SUMS" if main else ".sha256")
        for row in read(manifest, pin).decode("ascii").splitlines():
            digest, name = row.split("  ")
            if not main:
                assert name.startswith(kit + "/")
                name = name[len(kit) + 1:]
            if name in ("replay710.py", "replay.py", "replay45.py", "replay9.py"):
                continue
            if not (name.endswith((".py", ".sh", ".hpp", ".cpp")) or name == "ledger.tsv"):
                continue
            rel = Path("native" if main else "supplement") / name
            if rel in seen:
                assert seen[rel] == digest, rel
                continue
            raw = read(kit + "/" + name, digest)
            seen[rel] = digest
            if dst:
                path = dst / rel
                path.parent.mkdir(parents=True, exist_ok=True)
                with path.open("xb") as f:
                    f.write(raw)
    return sorted(used)


def load(path):
    spec = importlib.util.spec_from_file_location(path.stem, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def run(cwd, out, args, combined=False):
    print("Computing", out.name, flush=True)
    with out.open("xb") as f:
        result = subprocess.run(args, cwd=cwd, stdout=f, check=True,
                                stderr=subprocess.STDOUT if combined else None)
    return out.read_bytes(), f"{result.returncode}\n".encode("ascii")


def supplements(src, out, a):
    b = load(src / "audit45.py")
    c = load(src / "audit9.py")
    exe = out / "shape_check"
    subprocess.run(["g++", "-O3", "-std=c++17", "rank/shape_check.cpp",
                    "-o", exe], cwd=src, check=True)
    masks = out / "independent-shapes.txt"
    shapes, _ = run(src, masks, [exe])
    assert sha256(shapes).hexdigest() == a.SHAPES == b.SHAPES == c.SHAPES
    data, rc = run(src, out / "penthouse5.log",
                   PYTHON + ["check33/mid56/agents/algebra/check42/penthouse5.py"])
    assert a.penthouse(data, rc, fresh=True) == {43: 2142, 44: 1548}
    assert b.prior(data, rc, fresh=True) == 468
    rows = [s.rsplit(" ", 1)[0] for s in data.decode("ascii").splitlines() if s != a.BANNER]
    for n, bound, credit in zip(range(43, 48), [5892, 5367, 4356, 3381, 2376],
                                [0, 0, 0, 5 * 168, 3 * 382 + 2 * 294], strict=True):
        assert rows[n-18] == f"PASS {n} 8 ({bound}, 0)"
        assert bound + credit >= 4110 and bound + credit - 69 * (n+7) - 300 >= 84

    def solver(tag, program, params, roots=None):
        cmd = PYTHON + ["review3/" + program + ".py", *map(str, params), "--shapes", masks]
        if roots is not None:
            cmd += ["--roots", *map(str, roots)]
        return run(src, out / (tag + ".log"), cmd)

    for k in a.TARGETS:
        pair = solver(a.stem(k), "shortcut43/shortcut43", [k[0], k[3]])
        a.check_log(*pair, k, shapes)
    prefix = solver(b.PREFIX, "extend45/extend45", [45, 19], range(42))
    repair = solver(b.REPAIR, "extendAll/extendAll", [45, 19], range(42, 45))
    b.union(b.segment(b.PREFIX, *prefix, explicit=True), b.segment(b.REPAIR, *repair))
    joined = {}
    for n, k in c.KEYS.items():
        segments = []
        for tail in (False, True):
            pair = solver(c.name(n, tail), "extendAll/tariff", [n, k[3], 9], c.roots(n, tail))
            segments.append(c.parse(n, tail, *pair))
        joined[n] = c.joined(n, *segments)
    verified = set(a.TARGETS) | {b.KEY} | c.complete(joined)
    assert verified == SIX and all(a.required(k) == "7:" + a.REGULAR for k in verified)
    return verified


def ordinary(src, out, a):
    m = load(src / "audit710.py")
    raw = (src / "ledger.tsv").read_bytes()
    plan = m.parse(raw)
    assert list(plan) == a.all_keys()
    assert all(m.describe(k) == a.required(k) for k in plan)
    chosen = {k for k, item in plan.items() if item}
    assert chosen == a.read_ledger(raw) and set(plan) - chosen == SIX - {BOTH}
    assert len(chosen) == 705 and plan[BOTH][0] == "shore6"
    assert len({(k[0], h) for k in plan for h in m.active(k)}) == 39
    run(src / "fees", out / "cover59.log", PYTHON + ["cover.py", "59"], True)
    run(src / "fees", out / "fixedpair59.log", PYTHON + ["fixed_pair59.py"], True)
    m.fees(src, out, new=True)
    variants = sorted({plan[k][0] for k in chosen})
    assert len(variants) == 13
    for v in variants:
        subprocess.run(["sh", "build.sh"], cwd=src / "solvers" / v, check=True)
    verified = set()
    trials = base = zero = 0
    for k, item in plan.items():
        if item is None:
            continue
        v, _, reference, _ = item
        path = out / m.filename(k)
        data, _ = run(src / "solvers" / v, path, PYTHON + ["sound.py", a.key(k)], True)
        t, bounds = m.check_log(path, k, v, sha256(data).hexdigest(), reference)
        if k == (55, 6, 9, 24, 7):
            assert v == "keel6" and t == 545 and bounds[3] == 1499
        trials += t
        base += bounds[2] <= bounds[3]
        zero += t == 0
        verified.add(k)
    assert (trials, base, zero) == (467381, 176, 175)
    assert verified == chosen and Counter(k[4] for k in verified) == {6: 534, 7: 171}
    print("Ordinary trials", trials, "base certificates", base, "zero trials", zero)
    return verified


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--kits", type=Path, default=Path(__file__).resolve().parent)
    mode = p.add_mutually_exclusive_group(required=True)
    mode.add_argument("--list", action="store_true", help="check and list required inputs only")
    mode.add_argument("--out", type=Path, help="new directory for independent computation")
    args = p.parse_args()
    root = args.kits.resolve(strict=True)
    if args.list:
        print(*sources(root, None), sep="\n")
        return
    if sys.platform != "linux" or sys.maxsize < 2**32:
        raise SystemExit("Use 64-bit Linux")
    import resource
    soft, hard = resource.getrlimit(resource.RLIMIT_STACK)
    if soft != resource.RLIM_INFINITY and soft < 64 * 1024**2:
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, hard))
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    sources(root, out)
    os.environ.update(CXX="g++", CHECKFLAGS="-fsanitize=undefined -fno-sanitize-recover=all",
                      UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")
    a = load(out / "supplement/audit.py")
    extra = supplements(out / "supplement", out, a)
    standard = ordinary(out / "native", out, a)
    union = standard | extra
    assert standard & extra == {BOTH} and union == set(a.all_keys())
    assert Counter(k[4] for k in union) == {6: 539, 7: 171}
    print("CHECKED union 710 nominal inputs, 705 ordinary plus 6 supplements minus 1 overlap")


if __name__ == "__main__":
    main()
