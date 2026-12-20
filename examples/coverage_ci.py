"""Build and replay the public middle-range reduction, separately from the numerical runs.

Run from the repository root with Python 3.11 or later. See docs/inputs-ci.md.
The sole archived source needed for this dependency graph is CoprimePlane.lean.
No compiled project objects enter the build.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import subprocess as sp
import sys
import tarfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
KIT = ROOT / "buildkits/Lean/endpoint-review-v2"
SUP = KIT.parent / "supplement"
EXT = ROOT / "extensions"
SOURCE = {
    KIT: (9288, "71c8eaf7e5395e1a141221c20088523925f93504992b2cf960ed5959933d13da"),
    SUP: (52, "d349e4b9baf937051ea8adc554dff4113388c6c6228dedacfadee0bb22b59103"),
    EXT: (1229, "d97e9b3c38c0858d299e6f8fb85ec265bff0d0bb6d10c736520dde710e7b6d27"),
}
SHORT = "LeanNext/LargeHeightShortA.lean"
SHORT_SHA = "58965d80abe8728c2b1f0d680cdb661a3693a376ce973d3843b57265a71a2f77"
TOOLS = {
    "LargeHeightShortA.lean": "e9e6489876f74066f4c99235bcc694cb24a0a736e2251a46e295cc2194ca1a77",
    "CoverageInputs.lean": "75a02665ec143d2a541d24714acac7187e74b8a6d84bbaa5e24da3fdc7fed6d5",
    "ReleaseRanges.lean": "1021267ccfe3fee09e2c3913e9e11b350a32e28d8b414895ee7407135e5d5fee",
    "PrintCoverage.lean": "9d02fe8ac9db97549620ca41833ccb6ead6f0d45474dda651571113fd36212c5",
    "install_lean_ci.sh": "5a98ba4ef922cae8250bdddb7c7fa3b2def24902da8b363d09eb984fb784922e",
    "lean_from_source.py": "8bd56df72c840b60fd0b3e8c0d2e613350b176814194dec0306fecc8c6bbd7ba",
}
ARCHIVE = "erdos-272-lean-01.tar.gz"
MEMBER = "Conjectures/Erdos272/CoprimePlane.lean"
TARBALL = "64a3df8b3444b82d6501e83851eded23c1228efeb278b667afa815930272d752"
NAMES = [
    "Conjectures.Erdos272.sharp_star_bound",
    "Conjectures.Erdos272.Middle.HeightConclusion.every_point",
    "Conjectures.Erdos272.Middle.StarExtraJoin.pairs",
    "Conjectures.Erdos272.Middle.PublicCoverage.preliminary",
    "Conjectures.Erdos272.Middle.PublicCoverage.necessary",
    "Conjectures.Erdos272.Middle.ADJointLowerEnd.bound",
    "Conjectures.Erdos272.Middle.FixedBridge15Top.bound",
    "Conjectures.Erdos272.Middle.LargeHeightLabelFastComplete.uniform",
    "Conjectures.Erdos272.Middle.ReducedMiddle.box",
    "Conjectures.Erdos272.Middle.ReducedMiddle.tail",
    "Conjectures.Erdos272.Middle.ReleaseRanges.triples",
    "Conjectures.Erdos272.Middle.ReleaseRanges.complement",
    "Conjectures.Erdos272.Middle.MiddlePartition.choose_alternative",
    "Conjectures.Erdos272.Middle.PublicCoverage.unique_label",
    "Conjectures.Erdos272.Middle.PublicCoverage.filters",
    "Conjectures.Erdos272.Middle.PublicCoverage.selected",
    "Conjectures.Erdos272.Middle.PublicCoverage.counterexample",
]
AUDIT = "Extensions passed. Checked 12837 declarations in 1227 modules."


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def sha(path):
    with path.open("rb") as fp:
        return hashlib.file_digest(fp, "sha256").hexdigest()


def helper():
    require(sys.flags.isolated and __debug__ and sys.version_info >= (3, 11),
            "Use python3 -ISBu")
    for name, h in TOOLS.items():
        p = HERE / name
        require(not p.is_symlink() and sha(p) == h, "Changed " + name)
    return runpy.run_path(str(HERE / "lean_from_source.py"))


def catalog():
    files = {}
    for base, (size, pin) in SOURCE.items():
        p = base / "SHA256SUMS"
        require(not p.is_symlink() and sha(p) == pin, "Source manifest changed")
        rows = [line.split("  ") for line in p.read_text().splitlines()]
        require(len(rows) == size and len({n for h, n in rows}) == size, "Manifest length")
        for h, name in rows:
            if name.endswith(".lean"):
                require(name not in files and (base / name).resolve() == base / name
                        and (base / name).is_relative_to(base), name)
                files[name] = (base / name, h)
            elif base == KIT:
                require(sha(base / name) == h, name)
        print("Manifest", base.name, size, pin, flush=True)
    for name, h in TOOLS.items():
        if name == "LargeHeightShortA.lean":
            # Only in the new work tree, use the proven equivalent fast row
            # for the first ten boards. The original source stays pinned.
            src, orig = files[SHORT]
            require(orig == SHORT_SHA and sha(src) == orig, SHORT)
            target = "theorem first : scan (fun i => row (100+i)) 10 = true :="
            for p in [src, HERE / name]:
                lines = [s for s in p.read_text().splitlines() if s.startswith("theorem ")]
                require(len(lines) == 1 and lines[0].startswith(target), "Height statement")
            files[SHORT] = (HERE / name, h)
        elif name.endswith(".lean"):
            require(name not in files, name)
            files[name] = (HERE / name, h)
    return files


def archived(path, expected):
    require(path.is_file() and path.stat().st_size == 211561954 and
            sha(path) == TARBALL, "Lean release archive changed")
    with tarfile.open(path, "r|gz") as tf:
        for m in tf:
            if m.name != (KIT / MEMBER).relative_to(ROOT).as_posix():
                continue
            require(m.isfile() and m.size == 764456, MEMBER)
            data = tf.extractfile(m).read()
            require(hashlib.sha256(data).hexdigest() == expected, MEMBER)
            print("Archived module", MEMBER, expected)
            return data
    raise RuntimeError("Missing " + MEMBER)


def read_module(file, archive):
    path, h = file
    if path == KIT / MEMBER:
        return archived(archive, h)
    require(path.is_file() and not path.is_symlink(), str(path))
    data = path.read_bytes()
    require(hashlib.sha256(data).hexdigest() == h, "Changed " + str(path))
    return data


def prepare(work, archive=None):
    lib = helper()
    files = catalog()
    work.mkdir(parents=True, exist_ok=False)
    src = work / "src"
    src.mkdir()
    if archive is None:
        archive = work / ARCHIVE
        url = "https://github.com/samyakj5/erdos-272/releases/download/v3.7.2/" + ARCHIVE
        sp.run(["curl", "-fLsS", "--retry", "5", "--retry-all-errors",
                "--proto", "=https", "--proto-redir", "=https", "-o", archive, url],
               check=True)
    pending = ["CoverageInputs"]
    local, external = {}, set()
    while pending:
        m = pending.pop()
        if m in local:
            continue
        require(lib["FQ"].fullmatch(m), m)
        rel = lib["src"](m)
        data = read_module(files[str(rel)], archive)
        path = src / rel
        path.parent.mkdir(exist_ok=True, parents=True)
        path.write_bytes(data)
        imps = {x.decode("ascii") for x in lib["IMPORT"].findall(data)}
        imports = {d for d in imps if str(lib["src"](d)) in files}
        local[m] = sorted(imports)
        external.update(imps - imports)
        pending.extend(imports)
    require(len(local) == 1860 and "LeanNext" in local and "ReleaseRanges" in local
            and sum(m.startswith("LeanNext.") for m in local) == 1227, "Proof graph")
    require(all(x == "Std" or x.startswith("Mathlib.") for x in external)
            and len(external) == 30, "Unexpected external imports")
    with (work / "mathlib.txt").open("x") as f:
        print(*sorted(x for x in external if x.startswith("Mathlib.")), sep="\n", file=f)
    (work / "graph.json").write_text(json.dumps(local, sort_keys=True) + "\n")
    print("Selected", len(local), "modules from source.", flush=True)


def staged(work, lib, files):
    src = work / "src"
    require(src.is_dir() and not src.is_symlink(), "Missing work tree")
    local = json.loads((work / "graph.json").read_text())
    queue = ["CoverageInputs"]
    deps, hashes = {}, {}
    while queue:
        m = queue.pop()
        if m in deps:
            continue
        require(lib["FQ"].fullmatch(m), m)
        name = str(lib["src"](m))
        p = src / name
        require(p.is_file() and p.resolve() == p and sha(p) == files[name][1], name)
        hashes[name] = files[name][1]
        imps = {x.decode("ascii") for x in lib["IMPORT"].findall(p.read_bytes())}
        deps[m] = {d for d in imps if str(lib["src"](d)) in files}
        require(sorted(deps[m]) == local[m], "Changed imports " + name)
        queue.extend(deps[m])
    require(len(deps) == len(local) == 1860 and
            {str(p.relative_to(src)) for p in src.rglob("*") if not p.is_dir()} == set(hashes),
            "Missing or extra staged module")
    return deps, hashes


def check_axioms(text):
    """Accept Lean's line breaks only inside the printed bracketed lists."""
    valid = {"propext", "Classical.choice", "Quot.sound"}
    seen = []
    lines = iter(text.splitlines())
    for line in lines:
        if "axioms" not in line:
            continue
        if "' depends on axioms:" in line:
            while "]" not in line:
                extra = next(lines, None)
                require(extra and "axioms" not in extra, "Truncated axiom list")
                line += "\n" + extra
            m = re.fullmatch(r"'([^']+)' depends on axioms:\s*\[([^\[\]]+)\]", line)
            require(m, line)
            names = [s.strip() for s in m[2].split(",")]
            require(len(names) == len(set(names)) and set(names) <= valid, line)
        else:
            m = re.fullmatch(r"'([^']+)' does not depend on any axioms", line)
            require(m, line)
        seen.append(m[1])
    require(Counter(seen) == Counter(NAMES), "Axiom report incomplete")


def check(work, n, *, stage=None):
    lib, files = helper(), catalog()
    deps, hashes = staged(work, lib, files)
    require(1 <= n <= 4, "Use one to four workers")
    version = sp.check_output(["lean", "--version"], text=True).strip()
    require(lib["LEAN_COMMIT"] in version and "4.36.0" in version, "Compiler mismatch")
    print(version)
    os.chdir(KIT)
    paths = lib["packages"]((KIT / ".lake/packages").resolve())
    for p in paths:
        for name in ("Conjectures", "LeanNext", "Lean272", "CoverageInputs", "ReleaseRanges"):
            require(not (Path(p) / name).exists() and not (Path(p) / (name + ".olean")).exists(),
                    "Project library on dependency path")
    obj, report = work / "obj", work / "report"
    obj.mkdir()
    report.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj), *paths]), LEAN_NUM_THREADS="1")
    compiler = ["lean", "-j1", "-DautoImplicit=false", "-DwarningAsError=true"]
    os.chdir(work / "src")
    if stage is None:
        lib["build"](deps, obj, env, compiler, n, 0, hashes)
    elif not stage(work, env, deps, hashes, n):
        return
    built = work / "built.tsv"
    table = [row.split("\t") for row in built.read_text().splitlines()]
    require(len(table) == len(deps) and {r[0] for r in table} == set(deps), "Object list")
    for m, source, digest, duration in table:
        require(source == hashes[str(lib["src"](m))] and
                digest == sha(obj / lib["src"](m).with_suffix(".olean")), m)
    (report / "modules.tsv").write_bytes(built.read_bytes())
    print("Built", len(table), "modules. Record SHA256", sha(built), flush=True)
    for name in ("PrintCoverage", "AuditExtensions"):
        filename, log = name + ".lean", report / (name + ".txt")
        body = read_module(files[filename], None)
        if name == "PrintCoverage":
            print(body.decode(), end="")
        p = sp.run([*compiler, str(files[filename][0])], env=env, stdout=sp.PIPE,
                   stderr=sp.STDOUT, text=True, errors="replace")
        log.write_text(p.stdout)
        print(p.stdout if name == "PrintCoverage" or p.returncode else p.stdout[-350:], flush=True)
        p.check_returncode()
        if name == "PrintCoverage":
            check_axioms(p.stdout)
        else:
            require(AUDIT in p.stdout, "Extension audit totals")
    require(staged(work, lib, catalog()) == (deps, hashes), "Inputs changed")
    print("Starting a fresh Lean kernel replay of CoverageInputs and its imports.", flush=True)
    logfile = report / "Kernel.txt"
    with logfile.open("x") as log:
        result = sp.run(["leanchecker", "--fresh", "--verbose", "CoverageInputs"],
                        stdout=log, stderr=sp.STDOUT, env=env)
    print(logfile.read_text(errors="replace")[-1200:], flush=True)
    result.check_returncode()
    record = dict(revision=os.environ.get("GITHUB_SHA", "local"),
                  run=os.environ.get("GITHUB_RUN_ID", "local"), lean=version,
                  tools=TOOLS, statements=NAMES, module_count=len(table),
                  sha256={p.name: sha(p) for p in sorted(report.iterdir())})
    (report / "receipt.json").write_text(json.dumps(record, sort_keys=True, indent=2) + "\n")
    print("PASS 1860 modules, 17 axiom lists, 12837 extension declarations and fresh kernel replay.")
    print("These are necessary conditions. The upper bounds in the selected cases remain separate.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("stage", choices=["prepare", "check"])
    p.add_argument("work", type=Path, help="New directory outside the checkout")
    p.add_argument("--archive", type=Path, help="Use a local copy of " + ARCHIVE)
    p.add_argument("--jobs", type=int, default=3)
    args = p.parse_args()
    work = args.work.resolve()
    require(Path.cwd() == ROOT and not work.is_relative_to(ROOT), "Check root and work paths")
    if args.stage == "prepare":
        prepare(work, args.archive)
    else:
        require(not args.archive, "--archive is for prepare only")
        check(work, args.jobs)


if __name__ == "__main__":
    main()
