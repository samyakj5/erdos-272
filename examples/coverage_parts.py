"""Split the coverage proof by the dependency closures of four existing theorems.

Run on fresh workers of the same manual workflow. No action caches are used
for project code. For a single machine, use coverage_ci.py prepare and check.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import runpy
import shutil
import threading
import zipfile

HERE = Path(__file__).resolve().parent
ROOTS = ["StarExtraJoin", "ADJointLowerEnd", "ReducedMiddle", "FixedBridge15Top"]
# Each bit says whether the module is used by the corresponding root.
CLASS = {
    "1111": "core", "0111": "core",
    "1010": "prices", "0110": "triples", "0100": "triples",
    "0011": "height", "0001": "height",
    "1000": "pairs", "0010": "filters", "0000": "library",
}
LAYERS = [
    ("core",),
    ("checks",),
    ("prices", "triples", "height"),
    ("rows0", "rows1", "rows2", "rows3", "rows4", "panel0", "panel1", "panel2", "panel3", "panel4", "common0", "common1", "common2", "common3"),
    ("joinrows", "jointriples", "window"),
    ("scan0", "scan1", "scan2"),
    ("pairs",),
    ("filters", "extra0", "extra1", "extra2", "extra3", "extra4"),
    ("library",),
    ("audit",),
]
SIZES = dict(core=310, checks=17, prices=31, triples=183, height=311,
             rows0=4, rows1=4, rows2=4, rows3=4, rows4=4,
             panel0=23, panel1=22, panel2=22, panel3=22, panel4=22,
             common0=59, common1=59, common2=59, common3=59,
             joinrows=10, jointriples=4, window=15, scan0=10, scan1=10, scan2=10,
             pairs=53, filters=239, extra0=42, extra1=42, extra2=42, extra3=41, extra4=41,
             library=80, audit=2)


def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def source(name, digest):
    path = HERE / name
    require(not path.is_symlink() and hashlib.sha256(path.read_bytes()).hexdigest() == digest, name)
    return runpy.run_path(str(path))


main_driver = source("coverage_ci.py", "010a6baae3a84889ee2b417d73062ac8cd469eee5de5a0419abce35a78a8e64b")
main_driver["helper"]()
builder = source("endpoint_ci.py", "05d785e33021e7f93286a124e7f684c7d15b3d05d07733b2787fd2aaef7f1f05")
sha, check_rows = builder["sha"], builder["verify_record"]


def earlier(name):
    result = []
    for layer in LAYERS:
        if name in layer:
            return result
        result.extend(layer)
    raise ValueError(name)


def partition(deps):
    roots = [builder["closure"](deps, ["LeanNext." + m]) for m in ROOTS]
    groups = {k: set() for k in SIZES}
    for m in deps:
        mask = "".join("1" if m in r else "0" for r in roots)
        name = "audit" if m in {"CoverageInputs", "ReleaseRanges"} else CLASS[mask]
        if m.startswith("LeanNext.ADMixedOneCheck") or m == "LeanNext.ADMixedOne":
            require(name == "core", "Unexpected certificate " + m)
            name = "checks"
        groups[name].add(m)
    # Four independent ten-board checks per job. Keep their joint consequences
    # separate so that none can use an unchecked range.
    blocks = ["LeanNext.LargeHeightShortA"] + [
        "LeanNext.LargeHeightFast" + str(start) for start in range(110, 300, 10)]
    for i, m in enumerate(blocks):
        groups["height"].remove(m)
        groups["rows" + str(i // 4)].add(m)
    for m in groups["height"].copy():
        if builder["closure"](deps, [m]).intersection(blocks):
            groups["height"].remove(m)
            groups["joinrows"].add(m)
    # A cut isolates independent tables. Keep their prerequisites in the
    # source group and move every downstream proof to the destination.
    def cut(src, dest, label, n, families):
        selected = {m for m in groups[src] if m.startswith(families)}
        groups[src] -= selected
        for i, m in enumerate(sorted(selected)):
            groups[label + str(i % n)].add(m)
        for m in groups[src].copy():
            if builder["closure"](deps, [m]) & selected:
                groups[src].remove(m)
                groups[dest].add(m)

    cut("prices", "window", "panel", 5,
        ("LeanNext.StarCertIntervals", "LeanNext.StarCertWidths",
         "LeanNext.StarTariffMono", "LeanNext.StarWindowMono"))
    cut("triples", "jointriples", "common", 4, ("LeanNext.ADCommonBlock",))
    cut("window", "pairs", "scan", 3, ("LeanNext.StarWindowScan60X", "LeanNext.StarTariffScan51U112X"))
    cut("pairs", "library", "extra", 5, ("LeanNext.StarExtraChecks", "LeanNext.StarExtraMarkers"))
    require([k for layer in LAYERS for k in layer] == list(SIZES), "Unexpected layer order")
    require({k: len(v) for k, v in groups.items()} == SIZES, "Partition sizes")
    require(Counter(m for g in groups.values() for m in g) == Counter(deps.keys()),
            "Not a partition")
    for name, part in groups.items():
        available = set(part).union(*(groups[p] for p in earlier(name)))
        require(all(deps[m] <= available for m in part), "Missing dependency for " + name)
    return groups


def identity():
    return dict(source=builder["ticket"](), inventories=[h for _, h in main_driver["SOURCE"].values()],
                lean=builder["release"]["LEAN_COMMIT"], driver=sha(Path(__file__)))


def save(work, name, part, files, prior):
    obj = work / "obj"
    rows = (work / "core.tsv").read_text()
    check_rows(rows, part, files, obj)
    # Each module-mode output has five files, including its private declarations.
    paths = builder["members"](part, "core")
    sums = {p: sha(obj / p) for p in paths}
    meta = dict(identity=identity(), group=name, inputs=prior, rows=rows, objects=sums)
    archive = work / (name + ".zip")
    with zipfile.ZipFile(archive, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=2) as z:
        z.writestr("record.json", json.dumps(meta, sort_keys=True))
        for p in paths:
            z.write(obj / p, p)
    print("Packed", name, len(part), "modules", len(paths), "objects", sha(archive), flush=True)


def saved_build():
    """Only the 33 source jobs already verified in run 50556030999."""
    p = HERE.parent / "docs/ci-coverage/producers.json"
    require(not p.is_symlink() and sha(p) ==
            "932e60d4994f04597586f092fbbd6f67a81e3f8e5feeb1541963661578c734a6", "Producer record")
    data = json.loads(p.read_text())
    require(data["revision"] == "bab56f8c7f0ac0e5655e692603248edf5812e459"
            and data["run"] == 50556030999 and data["tools"] == main_driver["TOOLS"]
            and data["compiler"] == builder["release"]["LEAN_COMMIT"]
            and data["driver"] == "dc09a16834a52bbf35ad12621b471524975499824e1793b8bee496c7652eabfe"
            and set(data["parts"]) == set(data["jobs"]) == set(earlier("audit")), "Previous build")
    for name, job in data["jobs"].items():
        require(job["result"] == "success" and job["source"] == data["revision"]
                and job["name"] == name and job["count"] == SIZES[name], "Original job " + name)
        expected = [f'Checked {k} {SIZES[k]} modules {data["parts"][k]}' for k in earlier(name)]
        require(job["checked"] == expected, "Original input hashes " + name)
    return data


def restore(work, path, name, part, files, pins, prior=None):
    obj = work / "obj"
    paths = builder["members"](part, "core")
    expected = identity()
    if prior is not None:
        require(sha(path) == prior["parts"][name], "Previous artifact hash " + name)
        expected["source"][:2] = [prior["revision"], str(prior["run"])]
        expected["driver"] = prior["driver"]
    with zipfile.ZipFile(path) as z:
        require(z.namelist() == ["record.json", *paths], "Archive members " + name)
        record = json.loads(z.read("record.json"))
        require(record["identity"] == expected and record["group"] == name, "Build identity")
        require(record["inputs"] == {key: pins[key] for key in earlier(name)},
                "Inconsistent prerequisites " + name)
        require(set(record["objects"]) == set(paths), "Object inventory")
        for rel in paths:
            dest = obj / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(rel) as source_file, dest.open("xb") as out:
                shutil.copyfileobj(source_file, out, 1024 * 1024)
            require(sha(dest) == record["objects"][rel], "Changed " + rel)
    return check_rows(record["rows"], part, files, obj)


def show_capacity(work):
    """Report only the temporary build's progress and runner resource totals."""
    table = work / "core.tsv"
    rows = len(table.read_bytes().splitlines()) if table.exists() else 0
    free = shutil.disk_usage(work).free // (1024 * 1024)
    ram = Path("/proc/meminfo")
    memory = swap = "unknown"
    if ram.is_file():
        for line in ram.read_text().splitlines():
            if line.startswith("MemAvailable:"):
                memory = str(int(line.split()[1]) // 1024)
            if line.startswith("SwapFree:"):
                swap = str(int(line.split()[1]) // 1024)
    print("Completed", rows, "modules. Available MiB, disk", free, "memory", memory,
          "swap", swap, flush=True)


def status(work, finished):
    while not finished.wait(45):
        show_capacity(work)


def compile_layer(name, inputs, work, env, deps, files, n, *, resume=False):
    require(not resume or name == "audit", "Only the final audit can use this previous build")
    prior = saved_build() if resume else None
    groups = partition(deps)
    needed = earlier(name)
    require(not needed or {p.name for p in inputs.iterdir()} == {k + ".zip" for k in needed},
            "Missing or extra groups")
    records, pins = {}, {}
    for label in needed:
        archive = inputs / (label + ".zip")
        rows = restore(work, archive, label, groups[label], files, pins, prior)
        require(records.keys().isdisjoint(rows), "Duplicate module")
        records.update(rows)
        pins[label] = sha(archive)
        print("Checked", label, len(rows), "modules", pins[label], flush=True)
    # In core mode the endpoint compiler keeps all five output files and
    # compiles each source directly with Lean, without an import override.
    print("Building", name, len(groups[name]), "new modules on", n, "worker" if n == 1 else "workers", flush=True)
    if name == "checks":
        require(n == 1, "Run the independent table checks one at a time")
    done = builder["compile_part"]("core", work, env, deps, {"core": groups[name]}, files, n)
    require(done == groups[name] and records.keys().isdisjoint(done), "Repeated build")
    obj = work / "obj"
    require({str(p.relative_to(obj)) for p in obj.rglob("*.olean")} ==
            {builder["name_of"](m, ".olean") for m in set(records) | done}, "Unaccounted object")
    if name != "audit":
        save(work, name, done, files, pins)
        return False
    records.update(check_rows((work / "core.tsv").read_text(), done, files, obj))
    require(len(records) == 1860 and set(records) == set(deps), "Incomplete proof")
    with (work / "built.tsv").open("x") as f:
        for m in sorted(records):
            print(records[m], file=f)
    (work / "report/parts.json").write_text(json.dumps(pins, indent=2, sort_keys=True) + "\n")
    print("All 1,860 module records match their sources and compiled interfaces.", flush=True)
    return True


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("name", choices=SIZES)
    p.add_argument("work", type=Path)
    p.add_argument("incoming", type=Path)
    p.add_argument("--jobs", type=int, default=1)
    p.add_argument("--resume", action="store_true",
                   help="For audit only, verify and use the pinned 33 input archives of run 50556030999")
    args = p.parse_args()
    require(Path.cwd() == HERE.parent, "Run at the repository root")
    work, incoming = args.work.resolve(), args.incoming.resolve()
    require(not work.is_relative_to(HERE.parent) and not incoming.is_relative_to(HERE.parent),
            "Use a separate build directory")
    show_capacity(work)
    finished = threading.Event()
    progress = threading.Thread(target=status, args=(work, finished), daemon=True)
    progress.start()
    try:
        main_driver["check"](work, args.jobs, stage=lambda *a: compile_layer(
            args.name, incoming, *a, resume=args.resume))
    finally:
        finished.set()
        progress.join()
        show_capacity(work)


if __name__ == "__main__":
    main()
