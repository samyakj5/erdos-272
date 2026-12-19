"""Pin the v3.7.2 computation sources and exchange per-job receipts.

The workflow has read-only repository access. No network or credentials are
needed by the arithmetic programs. Each invocation has its own clean checkout.
"""
from __future__ import annotations
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import subprocess
import sys
import time
import zipfile

if not (__debug__ and sys.flags.isolated and sys.flags.dont_write_bytecode
        and sys.version_info >= (3, 11)):
    raise SystemExit("Use python3 -ISBu")

ROOT = Path.cwd().resolve()
K = ROOT / "buildkits"
BASE = Path(os.environ.get("RUNNER_TEMP", ROOT.parent / "replay-temp")).resolve()
IN = BASE / "incoming"
OUT = BASE / "out"
SOURCE = "772c528c81bfaeb614525fd5827a38850edb3c429d49313f626430b34a03811f"
ARCHIVES = "8910434b97fc9a1b093d46a80a2c963d1f9d5723"
PY = (sys.executable, "-IBu")
STRICT = (sys.executable, "-ISBu")
BIND = dict(revision=os.environ.get("GITHUB_SHA", "local"),
            run=os.environ.get("GITHUB_RUN_ID", "local"),
            buildkits=SOURCE)
ENV = {key: os.environ[key] for key in ("HOME", "PATH", "TMPDIR") if key in os.environ}
ENV.update(LC_ALL="C.UTF-8", PYTHONNOUSERSITE="1", PYTHONDONTWRITEBYTECODE="1",
           GOTOOLCHAIN="local", GOPROXY="off", GOSUMDB="off")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def sha(b):
    return hashlib.sha256(b).hexdigest()


def digest(p):
    with p.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def encoded(v):
    return json.dumps(v, sort_keys=True, separators=(",", ":")).encode()


def no_duplicates(items):
    result = {}
    for k, v in items:
        require(k not in result, "duplicate key " + k)
        result[k] = v
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=no_duplicates)


def safe(n):
    path = PurePosixPath(n)
    require(n and str(path) == n and not path.is_absolute() and "\\" not in n and
            all(not s.startswith(".") for s in path.parts) and path.parts
            and not any(ord(c) < 32 for c in n), "unsafe relative path")
    return n


def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(path.resolve() == path, str(path))
    with path.open("xb") as f:
        f.write(raw)


def verify_sources():
    inventory = parse((ROOT / "FILES.json").read_bytes())
    inputs = {p: v for p, v in inventory["files"].items() if p.startswith("buildkits/")}
    require(len(inputs) == 20477 and sha(encoded(inputs)) == SOURCE, "release input inventory")
    expected = {n for n, (_, _, part) in inputs.items() if part is None}
    for p in K.rglob("*"):
        require(not p.is_symlink(), "symlink " + str(p))
        if p.is_dir():
            continue
        n = p.relative_to(ROOT).as_posix()
        require(n in expected and p.is_file(), "unlisted " + n)
        expected.remove(n)
        h, length, _ = inputs[n]
        require(p.stat().st_size == length and digest(p) == h, "changed " + n)
    require(not expected, "missing release inputs")
    print("PASS clean v3.7.2 buildkit sources and 20,477-entry inventory", SOURCE)
    return inventory


def start():
    require(sys.platform == "linux" and platform.machine() == "x86_64", "Linux x86_64 required")
    require(not any(c.isspace() for c in str(ROOT)), "whitespace in checkout path")
    os.umask(0o077)
    OUT.mkdir(parents=True, exist_ok=False)
    print("Release", ARCHIVES, "workflow", BIND, "Python", sys.version, "root", ROOT)
    print(subprocess.check_output(["c++", "--version"], env=ENV, text=True).splitlines()[0])
    return verify_sources()


def run(args, cwd=ROOT, log=None, env=None):
    print("Run", *map(str, args[:6]), "in", cwd, flush=True)
    begin = time.monotonic()
    if log is None:
        subprocess.run(args, cwd=cwd, check=True, env=env or ENV)
    else:
        with log.open("xb") as f:
            proc = subprocess.run(args, cwd=cwd, env=env or ENV, stdout=f)
        if proc.returncode:
            print(log.read_bytes()[-2200:].decode(errors="replace"))
            proc.check_returncode()
    print("Exit 0 in %.1fs" % (time.monotonic() - begin), flush=True)


def pack(label, files):
    """Write an immutable ZIP with run, revision, exact paths and SHA-256 per member."""
    require(re.fullmatch("[a-z0-9-]+", label) and files, "invalid label or no records")
    meta = dict(BIND, label=label, files={})
    dst = OUT / (label + ".zip")
    with zipfile.ZipFile(dst, "x", zipfile.ZIP_DEFLATED, compresslevel=5) as z:
        for name, path in sorted(files.items()):
            require(safe(name) != "receipt.json" and path.is_file() and not path.is_symlink(),
                    "invalid receipt " + name)
            meta["files"][name] = [digest(path), path.stat().st_size]
            z.write(path, name)
        z.writestr("receipt.json", encoded(meta))
    print(label, len(files), "files, ZIP SHA256", digest(dst))
    return digest(dst)


def unpack(label, dest, *, expected=None, pin=None, limit=1 << 30):
    """Read only regular bytes. Never follow links, overlay files or unpack paths blindly."""
    src = IN / (label + ".zip")
    require(src.is_file() and not src.is_symlink() and (pin is None or digest(src) == pin),
            "absent or wrong archive " + label)
    with zipfile.ZipFile(src) as z:
        names = z.namelist()
        require(len(names) == len(set(names)) and "receipt.json" in names, "duplicate or missing file")
        require(sum(item.file_size for item in z.infolist()) <= limit, "oversized packet")
        meta = parse(z.read("receipt.json"))
        members = meta.pop("files")
        require(meta == dict(BIND, label=label) and members, "wrong run, revision or shard")
        require("receipt.json" not in members and set(names) == set(members) | {"receipt.json"},
                "packet inventory mismatch")
        if expected is not None:
            require(set(members) == set(expected), "wrong file set for " + label)
        for name, (h, length) in members.items():
            data = z.read(safe(name))
            require(len(data) == length and sha(data) == h, "corrupt " + name)
            put(dest / name, data)
    print("Checked", label, len(members), "files, ZIP SHA256", digest(src))
    return set(members)


def inventory_of(folder):
    return {p.relative_to(folder).as_posix(): p for p in folder.rglob("*") if p.is_file()}


def exact_packets(labels):
    actual = {p.name for p in IN.iterdir()}
    require(actual == {n + ".zip" for n in labels}, "unexpected or missing input packets")


def summary(lines):
    path = os.environ.get("GITHUB_STEP_SUMMARY")
    print(lines, flush=True)
    if path:
        with open(path, "a") as f:
            print(lines, file=f)
