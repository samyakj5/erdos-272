"""Public split replay for CoverageInputs. See docs/inputs-ci.md.

Every check uses the unmodified Lean 4.36.0 compiler and leanchecker. A
single build supplies all project objects. Check the immutable dependency
closures from an empty environment, check the subsequent modules against
their imports, and finally check the top-level proof. The full one-process
command remains available in coverage_ci.py.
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
import shutil
import subprocess as sp
import tempfile
import threading
import zipfile

HERE = Path(__file__).resolve().parent
DRIVER = HERE / "coverage_parts.py"
if hashlib.sha256(DRIVER.read_bytes()).hexdigest() != "f3429665dbecc561ffc1ab97b4196d88747505a4780a004b5f9b6b916f6f345a":
    raise RuntimeError("Unrecognized build driver")
PARTS = runpy.run_path(str(DRIVER))
MAIN = PARTS["main_driver"]
BUILD = PARTS["builder"]
require, sha = PARTS["require"], PARTS["sha"]
BASIC = ("base", "common0", "common1", "interval0", "interval1", "interval2", "interval3")
LATER = ("next0", "next1", "next2")
ALL = BASIC + LATER
DATA = ("modules.tsv", "objects.json", "parts.json", "PrintCoverage.txt", "AuditExtensions.txt",
        "imports.tsv", "plan.json", "build.json")
ENTRY = "CoverageInputs"
BRIDGE = "LeanNext"
WRAPPER = "ReplayRoot"
MODE = "split-leanchecker-4.36.0"
GROUPS = [1256, 434, 434, 270, 270, 270, 269, 103, 102, 102]


def encode(x):
    return json.dumps(x, sort_keys=True, indent=2) + "\n"


def digest(data):
    return hashlib.sha256(data).hexdigest()


def unique_json(data):
    def unique(pairs):
        require(len(dict(pairs)) == len(pairs), "Duplicate JSON entry")
        return dict(pairs)
    return json.loads(data, object_pairs_hook=unique)


def graph_plan(deps):
    """Compute the split at two independent families of long table proofs."""
    require(set(deps[ENTRY]) == {BRIDGE, "ReleaseRanges"}, "Proof imports")
    require(set(deps[BRIDGE]) == {m for m in deps if m.startswith("LeanNext.")}
            and len(deps[BRIDGE]) == 1227, "Import module")
    require(len(deps) == 1860 and BUILD["closure"](deps, [ENTRY]) == set(deps), "Graph")
    PARTS["partition"](deps)
    intervals = {m for m in deps if m.startswith("LeanNext.StarCertIntervals")}
    common = {m for m in deps if m.startswith("LeanNext.ADCommonBlock")}
    require((len(intervals), len(common)) == (59, 236), "Table counts")
    both = intervals | common
    reach = lambda nodes: BUILD["closure"](deps, nodes)
    base = {m for m in deps if not reach([m]) & both}
    tasks = {"base": base}
    for prefix, src, count in [("common", common, 2), ("interval", intervals, 4)]:
        for i in range(count):
            tasks[prefix + str(i)] = reach(sorted(src)[i::count])
    fresh = set().union(*tasks.values())
    require(len(fresh) == 1551 and both <= fresh, "Initial replay set")
    tail = sorted(set(deps) - fresh - {BRIDGE, ENTRY})
    require(len(tail) == 307 and all(m.startswith("LeanNext.") for m in tail), "Join set")
    for i, name in enumerate(LATER):
        tasks[name] = set(tail[i::3])
    require([len(tasks[k]) for k in ALL] == GROUPS, "Job sizes")
    require(Counter(m for k in LATER for m in tasks[k]) == Counter(tail), "Repeated join")
    require(fresh | set(tail) | {BRIDGE, ENTRY} == set(deps), "Union")
    plan = {}
    for key, mods in tasks.items():
        if key in BASIC:
            # Import only the maximal elements. The actual module list seen by Lean
            # must agree with this calculated closure, including shared imports.
            roots = mods - {d for m in mods for d in deps[m]}
            require(reach(roots) == mods, "Invalid fresh closure")
        else:
            roots = mods
            require(all(not any(q.startswith(m + ".") for q in deps) for m in mods),
                    "A module name would also select a submodule")
        plan[key] = dict(mode="fresh" if key in BASIC else "imports",
                         modules=sorted(mods), targets=sorted(roots))
    return plan


def run(args, path, env):
    p = sp.run(args, cwd=path, env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    if p.returncode:
        print(p.stdout[-5000:], flush=True)
        p.check_returncode()
    return p.stdout


def module_counts(work, env, root, expected):
    """Inspect Lean's real import table, including the declaration count of the umbrella."""
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        q = Path(tmp) / "InspectImports.lean"
        require(root in {ENTRY, WRAPPER}, "Root")
        q.write_text("import " + root + "\n" + r"""
import Lean.Elab.Command
import Lean.Util.CollectAxioms

open Lean Elab Command in
elab "#coverage_modules" : command => do
  let env ← getEnv
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for name in env.header.moduleNames, md in env.header.moduleData do
    let s := name.toString
    if s.startsWith "Conjectures." || s.startsWith "LeanNext." ||
        s.startsWith "Lean272." || s == "LeanNext" || s == "CoverageInputs" ||
        s == "ReleaseRanges" then
      if s.startsWith "LeanNext." || s == "CoverageInputs" || s == "ReleaseRanges" then
        for decl in md.constNames do
          let axioms ← collectAxioms decl
          let unexpected := axioms.filter fun ax => !allowed.contains ax
          unless unexpected.isEmpty do
            throwError "{decl} depends on unexpected axioms {unexpected}"
      logInfo m!"coverage-module {name} {md.constNames.size}"

#coverage_modules
""")
        out = run([*BUILD["COMPILER"], q.name], q.parent, env)
    counts = {}
    for line in out.splitlines():
        hit = re.fullmatch(r"coverage-module ([A-Za-z0-9_.]+) ([0-9]+)", line)
        require(hit and hit[1] not in counts, line)
        counts[hit[1]] = int(hit[2])
    require(set(counts) == set(expected), "Lean import graph differs from the source inventory")
    if root == ENTRY:
        require(counts[BRIDGE] == 0 and counts[ENTRY] > 0, "Unexpected declarations in the join")
        # The original audit is a Lean 'module'. This additional inspector
        # imports the entire proof without 'module', including private data.
        # Check both inventories and all their axiom dependencies.
        audit = (work / "report/AuditExtensions.txt").read_text()
        check_extension_counts(counts, audit)
    return counts


def check_extension_counts(counts, audit):
    matches = re.findall(r"^(LeanNext\.[\w.]+) passed\. Checked (\d+) declarations\.$", audit, re.M)
    public = {m: int(v) for m, v in matches}
    loaded = {m: v for m, v in counts.items() if m.startswith("LeanNext.")}
    print("LeanNext declarations in module audit and full import", sum(public.values()),
          sum(loaded.values()), flush=True)
    require(len(matches) == len(public) == 1227 and sum(public.values()) == 12837
            and MAIN["AUDIT"] in audit, "Module audit entries")
    require(set(public) == set(loaded), "Different module inventories")
    smaller = {m: (n, loaded[m]) for m, n in public.items() if loaded[m] < n}
    require(not smaller, "Missing declarations in full import " + str(list(smaller.items())[:8]))
    return sum(loaded.values())


def reports(work, env, files, deps):
    report = work / "report"
    source = MAIN["catalog"]()
    table = (work / "built.tsv").read_text()
    BUILD["verify_record"](table, set(deps), files, work / "obj")
    (report / "modules.tsv").write_text(table)
    for label in ("PrintCoverage", "AuditExtensions"):
        p, pin = source[label + ".lean"]
        require(sha(p) == pin, label)
        out = run([*BUILD["COMPILER"], str(p)], work / "src", env)
        if label == "PrintCoverage":
            print(out, flush=True)
            MAIN["check_axioms"](out)
        else:
            print(out[-350:], flush=True)
            require(MAIN["AUDIT"] in out, "Extension audit")
        (report / (label + ".txt")).write_text(out)
    counts = module_counts(work, env, ENTRY, deps)
    (report / "imports.tsv").write_text("".join(f"{m}\t{counts[m]}\n" for m in sorted(counts)))
    (report / "plan.json").write_text(encode(graph_plan(deps)))
    print("Lean reports the 1,860 expected project modules. LeanNext has no declarations.", flush=True)


def objects(work, deps):
    obj = work / "obj"
    found = {}
    for p in obj.rglob("*"):
        require(not p.is_symlink(), "Object symlink")
        if p.is_dir():
            continue
        require(p.is_file(), "Unexpected object")
        found[str(p.relative_to(obj))] = sha(p)
    wanted = set(BUILD["members"](set(deps), "core"))
    required = set(BUILD["members"](set(deps) - {ENTRY, "ReleaseRanges"}, "core"))
    required.update(BUILD["name_of"](m, ".olean") for m in (ENTRY, "ReleaseRanges"))
    require(required <= set(found) <= wanted, "Project object inventory")
    return found


def build_info(resume):
    return dict(source=PARTS["identity"](), mode=MODE, script=sha(Path(__file__)),
                resume=resume, tools=MAIN["TOOLS"], statements=MAIN["NAMES"])


def pack(work, deps, resume):
    report = work / "report"
    inventory = objects(work, deps)
    (report / "objects.json").write_text(encode(inventory))
    (report / "build.json").write_text(encode(build_info(resume)))
    dest = work / "checked.zip"
    with zipfile.ZipFile(dest, "x", compression=zipfile.ZIP_DEFLATED, compresslevel=2) as z:
        for rel in DATA:
            z.write(report / rel, "report/" + rel)
        for rel in sorted(inventory):
            z.write(work / "obj" / rel, "obj/" + rel)
    stamp = sha(dest)
    print("Compiled 1860 modules, verified 17 axiom lists and 12837 extension declarations.")
    print("Checked snapshot SHA256", stamp, flush=True)
    if os.environ.get("GITHUB_OUTPUT"):
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            print("snapshot=" + stamp, file=f)


def unpack(work, source, deps, files, expected):
    p = source / "checked.zip"
    require(re.fullmatch("[a-f0-9]{64}", expected) and sha(p) == expected, "Snapshot checksum")
    with zipfile.ZipFile(p) as z:
        inventory = unique_json(z.read("report/objects.json"))
        require(set(inventory) <= set(BUILD["members"](set(deps), "core")), "Unknown object")
        names = ["report/" + n for n in DATA] + ["obj/" + r for r in sorted(inventory)]
        require(z.namelist() == names, "Snapshot names")
        for rel in names:
            dest = work / rel
            dest.parent.mkdir(parents=True, exist_ok=True)
            with z.open(rel) as fin, dest.open("xb") as fout:
                shutil.copyfileobj(fin, fout, 1024 * 1024)
    require(objects(work, deps) == inventory, "Snapshot objects")
    report = work / "report"
    info = unique_json((report / "build.json").read_bytes())
    require(type(info["resume"]) is bool and info == build_info(info["resume"]), "Run identity")
    parts = unique_json((report / "parts.json").read_bytes())
    require(set(parts) == set(PARTS["earlier"]("audit")), "Producer set")
    if info["resume"]:
        require(parts == PARTS["saved_build"]()["parts"], "Pinned source jobs")
    BUILD["verify_record"]((report / "modules.tsv").read_text(), set(deps), files, work / "obj")
    plan = graph_plan(deps)
    require(unique_json((report / "plan.json").read_bytes()) == plan, "Recorded plan")
    print("Verified snapshot SHA256", expected, flush=True)
    return plan, inventory


def replay_target(target, fresh, cwd, env):
    flag = ["--fresh"] if fresh else []
    out = run(["leanchecker", *flag, "--verbose", target], cwd, env)
    marker = "replaying " + target + (" with --fresh" if fresh else "")
    require(out.splitlines() == [marker], "Unexpected checker output " + out[:400])
    print("PASS", marker, flush=True)
    return marker


def imported_counts(report):
    rows = [s.split("\t") for s in (report / "imports.tsv").read_text().splitlines()]
    counts = {k: int(v) for k, v in rows}
    require(len(counts) == len(rows) == 1860, "Import counts")
    return counts


def branch(work, env, name, spec, stamp):
    calls = []
    if name in BASIC:
        with tempfile.TemporaryDirectory(dir=work) as tmp:
            scratch = Path(tmp).resolve()
            src = scratch / (WRAPPER + ".lean")
            src.write_text("".join(f"import {m}\n" for m in spec["targets"]))
            local = dict(env, LEAN_PATH=str(scratch) + os.pathsep + env["LEAN_PATH"])
            run([*BUILD["COMPILER"], "-o", WRAPPER + ".olean", src.name], scratch, local)
            counts = module_counts(work, local, WRAPPER, spec["modules"])
            all_counts = imported_counts(work / "report")
            require(all(all_counts[m] == v for m, v in counts.items()), "Changed import counts")
            print("Project modules in this fresh environment", len(counts), flush=True)
            calls.append(replay_target(WRAPPER, True, scratch, local))
    else:
        for m in spec["targets"]:
            calls.append(replay_target(m, False, work / "src", env))
    result = dict(name=name, source=PARTS["identity"](), snapshot=stamp, plan=spec, calls=calls)
    path = work / (name + ".json")
    path.write_text(encode(result))
    print("Replay record", name, len(spec["modules"]), "modules", sha(path), flush=True)


def check_branch(name, spec, rec, stamp, ident):
    targets = (["replaying " + WRAPPER + " with --fresh"] if name in BASIC
               else ["replaying " + m for m in spec["targets"]])
    require(rec == dict(name=name, source=ident, snapshot=stamp, plan=spec, calls=targets),
            "Replay evidence " + name)


def join(work, env, plan, source, stamp, deps):
    report = work / "report"
    require(sorted(p.name for p in source.iterdir()) == sorted(k + ".json" for k in ALL),
            "Missing or extra branch")
    covered, input_hashes = set(), {}
    for name in ALL:
        path = source / (name + ".json")
        data = path.read_bytes()
        check_branch(name, plan[name], unique_json(data), stamp, PARTS["identity"]())
        input_hashes[name] = digest(data)
        (report / path.name).write_bytes(data)
        print("Verified replay", name, input_hashes[name], flush=True)
        covered.update(plan[name]["modules"])
    require(covered == set(deps) - {BRIDGE, ENTRY}, "Kernel coverage gap")
    counts = module_counts(work, env, ENTRY, deps)
    require(counts == imported_counts(report), "Changed declaration counts")
    require(counts[BRIDGE] == 0 and set(deps[BRIDGE]) <= covered, "Aggregation")
    require(set(deps[ENTRY]) <= covered | {BRIDGE}, "Top-level dependencies")
    MAIN["check_axioms"]((report / "PrintCoverage.txt").read_text())
    require(MAIN["AUDIT"] in (report / "AuditExtensions.txt").read_text(), "Audit")
    top = replay_target(ENTRY, False, work / "src", env)
    (report / "Kernel.txt").write_text(top + "\n")
    print("PASS 1551 distinct modules in 7 fresh closures, 307 modules against imports,"
          " LeanNext with zero declarations and the CoverageInputs proof.")
    print("This is a split replay. No single-process fresh replay or full middle-range proof is claimed.")
    return input_hashes


def main():
    p = argparse.ArgumentParser()
    p.add_argument("task", choices=["bundle", *ALL, "join"])
    p.add_argument("work", type=Path)
    p.add_argument("inputs", type=Path)
    p.add_argument("--resume", action="store_true")
    p.add_argument("--snapshot", default="")
    p.add_argument("--records", type=Path)
    args = p.parse_args()
    work, inputs = args.work.resolve(), args.inputs.resolve()
    require(Path.cwd() == HERE.parent and not work.is_relative_to(HERE.parent)
            and not inputs.is_relative_to(HERE.parent), "Separate work directories required")
    require(not args.resume or args.task == "bundle", "Unexpected resume")
    require((args.records is not None) == (args.task == "join"), "Expected branch records only at join")
    records = args.records.resolve() if args.records else None
    complete = False

    def execute(work, env, deps, files, n):
        nonlocal complete
        if args.task == "bundle":
            require(PARTS["compile_layer"]("audit", inputs, work, env, deps, files, n,
                                           resume=args.resume), "Incomplete build")
            reports(work, env, files, deps)
            # Check both invocation modes before the job fan-out. This small
            # test does not write a branch result or replace any replay.
            print("Preflight of both checker modes.", flush=True)
            replay_target("ReleaseRanges", True, work / "src", env)
            replay_target(ENTRY, False, work / "src", env)
            pack(work, deps, args.resume)
        else:
            plan, inventory = unpack(work, inputs, deps, files, args.snapshot)
            if args.task == "join":
                results = join(work, env, plan, records, args.snapshot, deps)
            else:
                branch(work, env, args.task, plan[args.task], args.snapshot)
            require(objects(work, deps) == inventory, "Project objects changed during replay")
        require(MAIN["staged"](work, MAIN["helper"](), MAIN["catalog"]()) == (deps, files),
                "Source changes during replay")
        if args.task == "join":
            report = work / "report"
            version = sp.check_output(["lean", "--version"], text=True).strip()
            receipt = dict(mode=MODE, build=PARTS["identity"](), script=sha(Path(__file__)),
                           lean=version, snapshot=args.snapshot, results=results,
                           sha256={p.name: sha(p) for p in sorted(report.iterdir())})
            (report / "receipt.json").write_text(encode(receipt))
            print("Checked receipt SHA256", sha(report / "receipt.json"))
        complete = True
        # This callback handles each phase itself. Do not invoke the separate
        # monolithic replay after this phase.
        return False

    stopped = threading.Event()
    thread = threading.Thread(target=PARTS["status"], args=(work, stopped), daemon=True)
    thread.start()
    try:
        MAIN["check"](work, 1, stage=execute)
        require(complete, "Missing replay phase")
    finally:
        stopped.set()
        thread.join()


if __name__ == "__main__":
    main()
