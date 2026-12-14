"""Check distribution bytes, unpack the six proof archives, or run small examples.

The mathematical replays have separate entry points. See README.md.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import runpy
import subprocess
import sys
import tarfile
import tempfile

ROOT = Path(__file__).resolve().parent


def require(flag, reason):
    if not flag:
        raise SystemExit(reason)


def safe(name):
    p = PurePosixPath(name)
    if name == ".gitattributes":
        return True
    return (bool(name) and not p.is_absolute() and name == str(p)
            and all(not x.startswith(".") for x in p.parts)
            and not any(c in name for c in "\\\r\n\0"))


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def inventory():
    data = json.loads((ROOT / "FILES.json").read_text(encoding="utf-8"))
    files, assets = data["files"], data["assets"]
    require(len(files) == len({p.casefold() for p in files}), "Ambiguous paths")
    for name, (h, size, part) in files.items():
        require(safe(name) and re.fullmatch("[0-9a-f]{64}", h) and size >= 0
                and (part is None or part in assets), f"Invalid file record {name}")
    for name, (h, size) in assets.items():
        require(re.fullmatch(r"erdos-272-(?:lean|n21)-[0-9]{2}\.tar(?:\.gz)?", name)
                and re.fullmatch("[0-9a-f]{64}", h) and size > 0, f"Invalid archive record {name}")
    return files, assets


def location(name):
    p = ROOT / name
    require(p.resolve() == p and not p.is_symlink(), f"Path alias or link at {name}")
    return p


def verify_file(p, h, size):
    require(p.is_file() and p.stat().st_size == size and digest(p) == h, f"Missing or changed file {p}")


def check(files, parts):
    count = total = 0
    for name, (h, size, part) in files.items():
        if part in parts:
            verify_file(location(name), h, size)
            count += 1
            total += size
    require(count, "Empty inventory")
    print(f"Verified {count:,} files ({total:,} bytes).", flush=True)


def unpack(files, path, part):
    expected = {n for n, (_, _, p) in files.items() if p == part}
    require(expected, f"No files assigned to {part}")
    with tarfile.open(path, "r|*", bufsize=1024 * 1024) as archive:
        for m in archive:
            n = m.name
            require(n in expected and m.isfile() and not m.linkname and not m.sparse,
                    f"Unexpected archive entry {n}")
            expected.remove(n)
            h, size, _ = files[n]
            require(size == m.size, f"Bad size for {n}")
            p = location(n)
            if p.exists():
                verify_file(p, h, size)
                continue
            p.parent.mkdir(exist_ok=True, parents=True)
            with archive.extractfile(m) as src, tempfile.NamedTemporaryFile(dir=p.parent, delete=False) as out:
                tmp = Path(out.name)
                try:
                    content = hashlib.sha256()
                    for block in iter(lambda: src.read(1024 * 1024), b""):
                        content.update(block)
                        out.write(block)
                    require(out.tell() == size and content.hexdigest() == h, f"Corrupt entry {n}")
                    out.flush()
                    os.link(tmp, p)
                finally:
                    tmp.unlink(missing_ok=True)
    require(not expected, f"Missing {len(expected)} entries in {part}")
    print(f"Restored {part}", flush=True)


def example(script, *args):
    task = [sys.executable, "-ISBu", str(ROOT / script), *args]
    return subprocess.run(task, stdout=subprocess.PIPE, text=True, check=True,
                          cwd=ROOT, stdin=subprocess.DEVNULL).stdout


def check_inputs():
    """Use the same readers as the arithmetic drivers, without launching a search."""
    kits = ROOT / "buildkits"

    def load(rel):
        return runpy.run_path(str(kits / rel))

    load("upper_direct.py")["inventory"]()
    load("four_release.py")["clean_inputs"]()
    load("verify79.py")["verify_sources"]()
    five = load("clean_five.py")
    for kind in ("port", "reed", "five"):
        five["check_inputs"](five[kind])
    six = load("k6PreKit/audit.py")
    require(len(six["verify_hashes"]()) > 0, "Empty size-six inventory")
    mixed = load("mixed/replay.py")
    with tempfile.TemporaryDirectory() as tmp:
        folder, _ = mixed["materialize"](Path(tmp).resolve())
        require(len(mixed["select"](folder / mixed["PLAN"])) == 41, "Missing mixed cases")
    with tempfile.TemporaryDirectory() as tmp:
        load("run_pairs.py")["stage_inputs"](Path(tmp).resolve())
    extra = example("buildkits/additionalChecks/verify.py", "--self-test")
    require("Inventory and validation self-tests passed." in extra, "Price self-test failed")
    spark = load("spark_full.py")
    agents = kits / "fourKit/agents"
    cpp = spark["read_source"](agents / "pairs/gap22/quad/spark/stairs.cpp", spark["CPP"])
    require(spark["guarded"](cpp.decode()) != cpp.decode(), "Missing diagnostic instrumentation")
    spark["read_source"](agents / "pairs/gap22/quad/spark/check.py", spark["PYTHON"])
    spark["placements"](agents / "structure/four_packet/pivots.tsv")
    print("Checked shared inputs, 41 mixed cases and the 7,295 diagnostic placements.")


def smoke():
    text = example("buildkits/Lean/endpoint-review-v2/correspondence.py")
    require("Pinned definitions, proposed answer and statement text match." in text,
            "No statement match reported")
    print(text.strip())
    paths = example("buildkits/pivot710.py", "--list").splitlines()
    require(len(paths) == 155 and len(set(paths)) == 155, "Incomplete pivot inputs")
    print("Verified 155 pivot input paths and source hashes.")
    text = example("examples/prices.py")
    require("plane bound 1567" in text and "Array base 1275" in text, "No plane-price result")
    print(text.strip())
    text = example("buildkits/upper_groups.py", "plan")
    require("Selected 256 groups covering 5298 early and 3696 late primary codes" in text,
            "Incomplete upper schedule")
    print(text.strip().splitlines()[-1])
    check_inputs()
    print("Startup checks passed. The long mathematical replays are separate.")


def main():
    require(sys.version_info >= (3, 11) and sys.flags.isolated and sys.flags.dont_write_bytecode
            and __debug__, "Use python3 -ISB verify.py with Python 3.11 or later.")
    a = argparse.ArgumentParser(description=__doc__)
    a.add_argument("mode", choices=("sources", "smoke", "unpack", "check", "list"))
    a.add_argument("directory", nargs="?", type=Path, help="Directory with the downloaded archives")
    a.add_argument("--only", choices=["lean", "n21"], help="Select one archive family for unpack or check")
    opts = a.parse_args()
    require((opts.mode == "unpack") == bool(opts.directory), "Specify a directory only with unpack")
    require(not opts.only or opts.mode in ("unpack", "check"), "Use --only with unpack or check")
    files, assets = inventory()
    parts = [k for k in assets if not opts.only or k.startswith(f"erdos-272-{opts.only}-")]
    if opts.mode == "list":
        for part in parts:
            h, size = assets[part]
            print(part, size, h)
        return
    if opts.mode == "check":
        check(files, {None, *parts})
        return
    check(files, {None})
    if opts.mode == "smoke":
        smoke()
    if opts.mode == "unpack":
        for part in parts:
            verify_file(opts.directory / part, *assets[part])
        for part in parts:
            unpack(files, opts.directory / part, part)
        check(files, set(parts))
        print("All selected archive contents match FILES.json.")


if __name__ == "__main__":
    main()
