"""Read the saved public build and split replay. Does not invoke Lean.

Run python3 -ISB examples/check_coverage_ci.py from the repository root.
Add --archive PATH to check CoprimePlane directly from the first release archive.
See docs/inputs-ci.md for the separate source build and individual kernel commands.
"""
from __future__ import annotations

import argparse
from graphlib import TopologicalSorter
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
SAVE = HERE.parent / "docs/ci-coverage/replay"
RUN = "50623428542"
REVISION = "f80d83af760ef09dd784548e6d744e7d941e3ba3"
JOB_HASH = "37fe3309c553693bf6e7847577cd8837afa47abc4bd22427336ccb5631dac9ae"
RECEIPT_HASH = "516c138abeaa33756b4b35074fd37a5b0ec00a364424a5be506b489931bb0eed"
URL = "https://github.com/samyakj5/erdos-272/actions/runs/"
KERNEL = runpy.run_path(str(HERE / "coverage_kernel.py"))
BUILD = KERNEL["PARTS"]
DRIVER = KERNEL["MAIN"]
require, sha = DRIVER["require"], DRIVER["sha"]
parse = KERNEL["unique_json"]


def read(name, digest):
    path = SAVE / name
    require(path.is_file() and not path.is_symlink() and sha(path) == digest, name)
    return path.read_text(encoding="utf-8")


def check_link(job, run, revision, attempt, label):
    require(job["result"] == "success" and job["source"] == revision
            and job["url"] == URL + str(run) + "/job/" + str(job["id"]), label)
    require(1 <= job["source_attempt"] <= attempt
            and (job["source_attempt"] == attempt) == (job["id"] == job["latest_id"]),
            "Wrong attempt " + label)
    art = job["artifact"]
    require(art["name"] == label and art["size_in_bytes"] > 0
            and re.fullmatch("sha256:[a-f0-9]{64}", art["digest"]), "Artifact " + label)


def check_jobs(report, parts, stamp):
    prior = BUILD["saved_build"]()
    require(report["run"] == URL + RUN and report["revision"] == REVISION
            and report["source_run"] == prior["run"] and report["conclusion"] == "success"
            and report["snapshot"] == stamp and parts == prior["parts"], "Run identity")
    previous = prior["jobs"]
    jobs = report["jobs"]
    require(set(jobs) == {"bundle", "join", *KERNEL["ALL"]}, "Replay jobs")
    all_jobs = list(previous.values()) + list(jobs.values())
    for field in ("id", "latest_id"):
        require(len({j[field] for j in all_jobs}) == len(all_jobs) == 45, "Duplicate job")
    require(len({j["artifact"]["id"] for j in all_jobs}) == 45, "Duplicate upload")
    for ix, layer in enumerate(BUILD["LAYERS"][:-1]):
        for name in layer:
            j = previous[name]
            check_link(j, prior["run"], prior["revision"], prior["attempt"], f"coverage-{ix}-{name}")
            require(all(previous[x]["finished"] <= j["started"] for x in BUILD["earlier"](name))
                    and j["finished"] <= jobs["bundle"]["started"], "Build order")
    for name, j in jobs.items():
        label = {"bundle": "checked-coverage", "join": "coverage-kernel-report"}.get(
            name, "kernel-branch-" + name)
        check_link(j, RUN, REVISION, report["attempt"], label)
        if name in KERNEL["ALL"]:
            require(jobs["bundle"]["finished"] <= j["started"] <= j["finished"]
                    <= jobs["join"]["started"], "Replay order")


def check_modules(table, objects, lib, archive):
    files = DRIVER["catalog"]()
    found = {}
    for row in table.splitlines():
        m, source, digest, seconds = row.split("\t")
        require(m not in found and lib["FQ"].fullmatch(m) and re.fullmatch(r"[0-9a-f]{64}", digest)
                and re.fullmatch(r"\d+\.\d{3}", seconds), m)
        require(objects[BUILD["builder"]["name_of"](m, ".olean")] == digest, "Object hash " + m)
        name = str(lib["src"](m))
        entry = files[name]
        require(entry[1] == source, name)
        if name == DRIVER["MEMBER"] and archive is None:
            # Recorded import of the release-only source. Supply the archive
            # to check this edge and the source bytes directly.
            found[m] = {"Conjectures.Erdos272.ReserveGridVolume"}
            continue
        data = DRIVER["read_module"](entry, archive)
        found[m] = {dep for x in lib["IMPORT"].findall(data)
                    if str(lib["src"](dep := x.decode("ascii"))) in files}
    require(len(found) == 1860 and sum(m.startswith("LeanNext.") for m in found) == 1227,
            "Module inventory")
    require(all(ds <= found.keys() for ds in found.values()), "Missing prerequisite")
    must = BUILD["builder"]["members"](set(found) - {"CoverageInputs", "ReleaseRanges"}, "core")
    require(set(must) <= set(objects) <= set(BUILD["builder"]["members"](set(found), "core"))
            and all(re.fullmatch("[a-f0-9]{64}", x) for x in objects.values()), "Object inventory")
    if archive is not None:
        require(BUILD["builder"]["closure"](found, ["CoverageInputs"]) == set(found), "Module set")
        BUILD["partition"](found)
        print("Matched all 1,860 source files, their dependencies and the build partition.")
    else:
        print("Matched 1,859 source files and the release manifest entry for CoprimePlane.")
    return found


def check_partition(deps, plan):
    """Reconstruct coverage from the recorded targets in dependency order."""
    order = list(TopologicalSorter(deps).static_order())
    require(len(order) == 1860 and order[-1] == "CoverageInputs", "Dependency order")
    fresh, modules = set(), []
    for name, group in plan.items():
        roots = set(group["targets"])
        require(roots and roots <= deps.keys() and len(roots) == len(group["targets"]), name)
        if group["mode"] == "fresh":
            # With each target include all of its imports, in reverse topological order.
            for key in reversed(order):
                if key in roots:
                    roots.update(deps[key])
            fresh.update(roots)
        else:
            require(group["mode"] == "imports", name)
            modules.extend(roots)
        require(sorted(roots) == group["modules"], "Claimed module list " + name)
    require(len(fresh) == 1551 and len(modules) == len(set(modules)) == 307
            and not fresh.intersection(modules), "Replay sizes")
    require(set(deps) - fresh - set(modules) == {"LeanNext", "CoverageInputs"},
            "Uncovered prerequisite")
    require(deps["LeanNext"] <= fresh | set(modules)
            and deps["CoverageInputs"] == {"LeanNext", "ReleaseRanges"}, "Final imports")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--archive", type=Path, help="Local erdos-272-lean-01.tar.gz from release v3.7.2")
    args = p.parse_args()
    lib = DRIVER["helper"]()
    receipt = parse(read("receipt.json", RECEIPT_HASH))
    stamp = receipt["snapshot"]
    ident = dict(source=[REVISION, RUN, lib["INVENTORY"]], inventories=[v for _, v in DRIVER["SOURCE"].values()],
                 lean=lib["LEAN_COMMIT"], driver=sha(HERE / "coverage_parts.py"))
    require(receipt["build"] == ident and receipt["mode"] == KERNEL["MODE"]
            and receipt["script"] == sha(HERE / "coverage_kernel.py")
            and re.fullmatch("[0-9a-f]{64}", stamp) and "4.36.0" in receipt["lean"]
            and ident["lean"] in receipt["lean"], "Wrong build")
    labels = KERNEL["ALL"]
    hashes = receipt["sha256"]
    require(set(hashes) == set(KERNEL["DATA"]) | {"Kernel.txt"} | {k + ".json" for k in labels},
            "Report contents")
    records = {k: read(k, v) for k, v in hashes.items()}
    require(parse(records["build.json"]) == dict(source=ident, script=receipt["script"], mode=KERNEL["MODE"],
                                                resume=True, statements=DRIVER["NAMES"], tools=DRIVER["TOOLS"]),
            "Wrong compiler inputs")
    check_jobs(parse(read("jobs.json", JOB_HASH)), parse(records["parts.json"]), stamp)
    deps = check_modules(records["modules.tsv"], parse(records["objects.json"]), lib, args.archive)
    names = KERNEL["graph_plan"](deps)
    recorded = parse(records["plan.json"])
    require(names == recorded, "Replay partition")
    check_partition(deps, recorded)
    require(receipt["results"] == {k: hashes[k + ".json"] for k in labels}, "Replay outputs")
    for k in labels:
        KERNEL["check_branch"](k, names[k], parse(records[k + ".json"]), stamp, ident)
    counts = KERNEL["imported_counts"](SAVE)
    require(set(counts) == set(deps) and counts["LeanNext"] == 0 and counts["CoverageInputs"] > 0,
            "Join module declarations")
    for key in ["PrintCoverage.txt", "AuditExtensions.txt"]:
        require(records[key] == (SAVE.parent / "build" / key).read_text(encoding="utf-8"),
                "Prior audit changed " + key)
    require(KERNEL["check_extension_counts"](counts, records["AuditExtensions.txt"]) == 32926,
            "Extension declaration count including private imports")
    DRIVER["check_axioms"](records["PrintCoverage.txt"])
    require(records["Kernel.txt"] == "replaying CoverageInputs\n", "Final module")
    print("Matched 33 source jobs, the shared build, ten replay jobs and the final proof check.")
    print("This reads saved evidence. It does not invoke Lean or establish the remaining case bounds.")


if __name__ == "__main__":
    main()
