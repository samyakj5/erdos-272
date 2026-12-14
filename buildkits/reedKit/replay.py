"""Verify the supplied arithmetic or rebuild the complete 25–30 calculation."""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
BOARDS = tuple(range(25, 31))
SOURCES = "ledger.cpp lavender.cpp thicket.cpp cones.cpp foliage.cpp shrink.cpp forest.cpp forest.h".split()
PYTHON = "review.py special.py check_level.py".split()
FILES = ({"GUIDE.md", "replay.py"} | {"src/" + f for f in SOURCES}
         | {"audit/" + f for f in PYTHON} | {f"expected/{n}.txt" for n in BOARDS})


def require(value, why):
    if not value:
        raise RuntimeError(why)


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def check_package():
    manifest = ROOT / "SHA256SUMS"
    listed = set()
    for line in manifest.read_text(encoding="ascii").splitlines():
        value, name = line.split("  ", 1)
        require(name in FILES and name not in listed, "Bad manifest entry " + name)
        listed.add(name)
        path = ROOT / name
        require(path.is_file() and not path.is_symlink() and digest(path) == value,
                "Digest mismatch for " + name)
    require(listed == FILES, "Manifest is incomplete")
    return digest(manifest)


def normalize(data):
    """Remove only the two-decimal CPU time in each complete ROW record."""
    require(data.endswith(b"\n"), "Truncated ledger")
    return re.sub(rb"(?m)^(ROW [0-9]+ [0-9]+ [0-9]+ 0) [0-9]+\.[0-9]{2}$", rb"\1", data)


def arithmetic():
    command = [sys.executable, "-IB", "audit/review.py"]
    raw = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout
    print(raw.decode("ascii"), end="")
    return raw


def full(directory, compiler, manifest, arithmetic_output):
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]*", directory),
            "Supply a new simple directory name")
    require(re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9+_.-]*", compiler),
            "Supply a compiler name on PATH")
    tool = shutil.which(compiler)
    require(tool, "Compiler not found")
    tool = Path(tool).absolute()
    out = ROOT / directory
    out.mkdir(mode=0o700)
    flags = ["-std=c++17", "-O3", "-UNDEBUG", "-fsanitize=undefined",
             "-fno-sanitize-recover=all", "src/ledger.cpp", "-o", directory + "/ledger"]
    version = subprocess.run([str(tool), "--version"], cwd=ROOT,
                             stdout=subprocess.PIPE, check=True).stdout
    record = {"manifest_sha256": manifest, "compiler": compiler,
              "driver_sha256": digest(tool), "compiler_version_sha256": hashlib.sha256(version).hexdigest(),
              "compiler_version_first_line": version.decode(errors="replace").splitlines()[0],
              "arguments": flags, "python": sys.version.split()[0],
              "interpreter_sha256": digest(Path(sys.executable)), "steps": []}
    (out / "arithmetic.txt").write_bytes(arithmetic_output)
    print("Compiling src/ledger.cpp", flush=True)
    subprocess.run([str(tool), *flags], cwd=ROOT, check=True)
    binary = out / "ledger"
    binary_hash = digest(binary)
    record.update(binary_sha256=binary_hash, build_exit=0)
    for n in BOARDS:
        require(digest(binary) == binary_hash, "Verifier changed between boards")
        print("Checking board", n, flush=True)
        command = [directory + "/ledger", str(n)]
        raw = subprocess.run(command, cwd=ROOT, stdout=subprocess.PIPE, check=True).stdout
        log = out / f"{n}.log"
        log.write_bytes(raw)
        clean = normalize(raw)
        require(clean == (ROOT / "expected" / f"{n}.txt").read_bytes(),
                f"Numerical comparison failed for n={n}")
        record["steps"].append({"arguments": command, "exit": 0,
                                "stdout_sha256": digest(log),
                                "normalized_sha256": hashlib.sha256(clean).hexdigest()})
    print("Checking the exceptional case independently", flush=True)
    args = ["-IB", "audit/check_level.py", "--refine"]
    data = subprocess.run([sys.executable, *args], cwd=ROOT, stdout=subprocess.PIPE,
                          check=True).stdout
    (out / "exception.txt").write_bytes(data)
    lines = data.decode("ascii").splitlines()
    require("range 0 3113 stride 1 refining True" in lines and
            "tested branches passed in range 0 3113 stride 1" in lines,
            "Incomplete independent exception check")
    record["steps"].append({"python_arguments": args, "exit": 0,
                            "stdout_sha256": digest(out / "exception.txt")})
    require(check_package() == manifest and digest(binary) == binary_hash
            and digest(tool) == record["driver_sha256"], "Input or executable changed")
    record["arithmetic_sha256"] = digest(out / "arithmetic.txt")
    (out / "provenance.json").write_text(json.dumps(record, indent=2, sort_keys=True)
                                         + "\n", encoding="utf-8")
    print("Full numerical replay and independent exception check passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--replay", metavar="OUTPUT", help="build and run in a new directory")
    parser.add_argument("--compiler", default="c++", help="C++17 driver on PATH")
    args = parser.parse_args()
    require(sys.version_info >= (3, 11) and __debug__, "Use Python 3.11+ with assertions")
    manifest = check_package()
    data = arithmetic()
    if args.replay is not None:
        full(args.replay, args.compiler, manifest, data)
    else:
        print("Manifest and arithmetic passed. Conditional searches were skipped.")


if __name__ == "__main__":
    main()
