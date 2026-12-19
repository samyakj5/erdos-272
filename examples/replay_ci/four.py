"""Distributed audit of sections 7 and Appendix C. No release source is edited."""
import ast
from collections import Counter
import os
from pathlib import Path
import re
import shutil
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from records import (ROOT, K, IN, OUT, BASE, PY, STRICT, require, put, digest, pack, unpack,
                     exact_packets, run, start, summary, inventory_of)

SLOTS = 48
KIT = K / "fourKit"
H = KIT / "agents/structure/four_packet"
TRACE = H / "fresh4-traces"
TARGET = H / "fresh4"
GUARD = "04180"
HEADER = "JOBS 9814 of 9814 historical_hours 174.96"
TIMES = ROOT / "docs/logs/10-progress.txt"
COST_HASH = "675ed461c4af88aa4ab74be96d68b0792197b59deba6a1b19c1686edc580ef68"
CODE = r"[0-9]{5}(?:-[acr][0-9]{2})?"
PARTS = ["part-%02d" % i for i in range(SLOTS)]


def parse_plan(lines):
    require(len(lines) == 9815 and lines[0] == HEADER, "wrong complete plan")
    plan = {}
    for entry in lines[1:]:
        code, family, estimate, folder, args = entry.split(" ", 4)
        require(re.fullmatch(CODE, code) and code not in plan, "unexpected or repeated ID")
        plan[code] = entry
    require(list(plan)[874] == GUARD and plan[GUARD].endswith(" -IBu range390.py 31 10 1 11"),
            "guard must be run separately")
    return plan


def split(plan):
    # Only old durations are used, solely to balance the load. The fresh plan
    # determines all IDs and commands. Historical results cannot supply a receipt.
    require(digest(TIMES) == COST_HASH, "scheduling file")
    millis = {}
    for row in TIMES.read_text().splitlines():
        if row.startswith("DONE "):
            _, code, _, cost = row.split()
            require(code not in millis, "repeated duration")
            millis[code] = max(1, round(float(cost) * 1000))
    require(millis.keys() == plan.keys() - {GUARD}, "cost domain")
    bins = {part: [] for part in PARTS}
    weights = {part: 0 for part in PARTS}
    for code in sorted(millis, key=lambda c: (-millis[c], c)):
        target = min(PARTS, key=lambda t: (weights[t], t))
        bins[target].append(code)
        weights[target] += millis[code]
    require(all(bins.values()) and Counter(c for b in bins.values() for c in b) ==
            Counter(plan.keys() - {GUARD}), "non-partition")
    return bins


def progress(lines, selected, plan):
    expected = set(selected)
    n = len(selected)
    require(n == len(expected) and GUARD not in expected and len(lines) == 2*n+3,
            "wrong row count")
    require(re.fullmatch(rf"JOBS {n} of 9814 historical_hours [0-9]+\.[0-9]+", lines[0])
            and lines[-1] == f"SUBSET only {n} jobs", "shard boundary")
    tally, sep, elapsed = lines[-2].partition(" time ")
    require(tally == "TOTAL " + str({"PASS": n}) and sep and re.fullmatch(r"\d+\.\d+", elapsed),
            "shard total, failure or unexpected resume")
    begun, done = set(), set()
    for row in lines[1:-2]:
        event, code, family, rest = row.split(" ", 3)
        require(code in expected and family == plan[code].split()[1], "job outside allocation")
        if event == "START":
            require(code not in begun and row == "START " + plan[code], "command drift or repeat")
            begun.add(code)
        else:
            require(event == "DONE" and code in begun and code not in done and
                    re.fullmatch(r"\d+\.\d{1,3}", rest), "unexpected completion")
            done.add(code)
    require(begun == done == expected, "partial shard")


def plan_from_trace():
    return parse_plan((TRACE / "plan.out").read_text().splitlines())


def build(fresh):
    old = set(inventory_of(KIT))
    fresh.grid_command("review4.py", complete=False)
    require(not fresh.objects(), "pre-existing binaries")
    TRACE.mkdir()
    for action in ("build", "imports"):
        fresh.command("smoke.py", action, 4, save=TRACE / (action + ".out"))
        last = (TRACE / (action + ".out")).read_text().splitlines()[-1]
        require(last.startswith("SUMMARY " + action) and last.endswith(" failed 0 []"), action)
        print(last)
    objects = fresh.objects()
    require(objects, "empty build")
    put(TRACE / "objects.sha256", objects.encode())
    fresh.command("edition3.py", "plan", save=TRACE / "plan.out")
    fresh.command("audit_routes4.py", TRACE / "plan.out")
    allocation = split(plan_from_trace())
    sizes = [len(group) for group in allocation.values()]
    print("PASS", sum(sizes), "assigned over", SLOTS, "shards plus guard", GUARD)
    fresh.pins()
    files = {n: p for n, p in inventory_of(KIT).items() if n not in old}
    require(all(n.endswith((".so", ".cpp", ".py", ".out", ".sha256")) for n in files),
            "unexpected product")
    pin = pack("native", files)
    if "GITHUB_OUTPUT" in os.environ:
        with open(os.environ["GITHUB_OUTPUT"], "a") as f:
            print("sha256=" + pin, file=f)


def restore(fresh):
    pin = os.environ["NATIVE_SHA256"]
    require(re.fullmatch("[a-f0-9]{64}", pin), "missing independent native archive pin")
    unpack("native", KIT, pin=pin)
    require((TRACE / "objects.sha256").read_text() == fresh.objects(), "object mismatch")
    require(not TARGET.exists() and not fresh.GUARD.exists(), "non-blank output")
    fresh.pins()
    plan = plan_from_trace()
    return plan, split(plan)


def shard(fresh, release, label):
    plan, bins = restore(fresh)
    ids = bins[label]
    output = TRACE / (label + ".txt")
    print("Running", label, len(ids), "fresh jobs on four workers")
    run([*PY, "-c", release.SERIALIZE_PRINT, "run", "--workers", "4", "--ids",
         ",".join(ids), "--out", "fresh4"], cwd=H, log=output)
    progress(output.read_text().splitlines(), ids, plan)
    logs = inventory_of(TARGET)
    require(set(logs) == {c + ".log" for c in ids}, "partial output")
    require((TRACE / "objects.sha256").read_text() == fresh.objects(), "object change")
    fresh.pins()
    pack(label, {output.name: output, **logs})
    print("PASS", label, len(ids), "fresh starts and completions, no previous results used")


def companion(label):
    out = BASE / (label + ".txt")
    if label == "common":
        run([*PY, "four_release.py", "common"], cwd=K, log=out)
        last = "PASS independent common comparison, 2448 runs, 222876 boxes, 0 different paths"
    else:
        run([*STRICT, "spark_full.py", "fourKit"], cwd=K, log=out)
        last = "PASS spark full 7295 read_before 0 overflow 0"
    rows = out.read_text().splitlines()
    require(rows[-1] == last and len(rows) == (225 if label == "common" else 7296), label)
    print(last)
    pack(label, {out.name: out})


def check_traces(jobs, strict, fastfern, portable):
    # Replace just fresh4's single-process trace envelope. Validate every
    # original launch against the unfiltered plan, with no reconstructed events.
    plan = plan_from_trace()
    require(list(jobs) == list(plan), "order")
    for c, (i, job) in jobs.items():
        args = job.argv
        if portable.legacy(job) or fastfern.applicable(job):
            args = (*args[:-3], "--fast84", "--fast104", *args[-3:])
        require(plan[c] == " ".join((c, job.family, str(job.estimate), job.subdir, *args)), c)
    for label, ids in split(plan).items():
        progress(strict.read(TRACE / (label + ".txt")), ids, plan)
    print("PASS 9813 START and DONE pairs, 48 disjoint shards, guard checked separately")


def compare_spark(plan, spark):
    import spark_full
    keys = spark_full.placements(H / "pivots.tsv")
    seen = {}
    for code, line in plan.items():
        if " -IBu replay_center.py spark " not in line:
            continue
        for row in (TARGET / (code + ".log")).read_text().splitlines()[:-1]:
            tag, name, *fields = row.split()
            n, h, c, p, ok, nodes = map(int, fields)
            key = n, h, c, p
            require((tag, name, ok) == ("CELL", "spark", 1) and key not in seen, "cell")
            seen[key] = nodes
    require(sorted(seen) == keys and sum(seen.values()) == 10021208, "SPARK domain or nodes")
    expected = ["CELL spark %d %d %d %d 1 %d" % (*k, seen[k]) for k in keys]
    require(spark.read_text().splitlines() == expected + ["PASS spark full 7295 read_before 0 overflow 0"],
            "guarded and unguarded comparisons disagree")
    print("PASS 7295 guarded placements agree individually, 10021208 nodes")


def join(fresh):
    exact_packets(["native", "common", "spark", *PARTS])
    plan, bins = restore(fresh)
    for name in ["common", "spark"]:
        unpack(name, TRACE, expected=[name + ".txt"])
    require((TRACE / "common.txt").read_text().splitlines()[-1] ==
            "PASS independent common comparison, 2448 runs, 222876 boxes, 0 different paths", "common")
    TARGET.mkdir()
    # The sole guarded job has exclusive access during installation. Its raw
    # output stays hard linked for both full audits, as in fresh4.run.
    fresh.guarded("run", "--schedulers-idle", "--install-after-run")
    fresh.guarded("audit")
    require(list(TARGET.iterdir()) == [TARGET / "04180.log"], "guard installation")
    for label, ids in bins.items():
        filenames = [code + ".log" for code in ids]
        temp = BASE / label
        unpack(label, temp, expected=[label + ".txt", *filenames])
        progress((temp / (label + ".txt")).read_text().splitlines(), ids, plan)
        put(TRACE / (label + ".txt"), (temp / (label + ".txt")).read_bytes())
        for name in filenames:
            put(TARGET / name, (temp / name).read_bytes())
    require(set(inventory_of(TARGET)) == {c + ".log" for c in plan}, "full coverage")
    fresh.traces = check_traces
    fresh.audit(True)
    pin = digest(TRACE / "index.tsv")
    fresh.audit(False)
    require(digest(TRACE / "index.tsv") == pin, "index change")
    compare_spark(plan, TRACE / "spark.txt")
    audit = (TRACE / "audit.out").read_text().splitlines()
    require("PASS 1380 price vectors 171344 supplemental inequalities, minimum slack 61332" in audit,
            "supplemental comparison")
    report = inventory_of(TRACE)
    for code in ("04180", "03229", "03230"):
        report[code + ".log"] = TARGET / (code + ".log")
    report["04180.json"] = fresh.GUARD / "04180.json"
    pack("four-report", report)
    summary("## Four-point and SPARK computations passed\n\n"
            "9,814 receipts, including the guarded 04180, passed both full audits. "
            "All 7,295 SPARK placements match. The 171,344 inequalities have minimum slack 61,332. "
            "The independent common calculation checked 2,448 runs and 222,876 boxes.\n\n"
            "Index SHA-256: " + pin + "\n\nThe companion bounds and the written reductions are separate.")


def main(label):
    start()
    require(label in ["build", "common", "spark", "join", *PARTS], label)
    if label in ("common", "spark"):
        companion(label)
        return
    sys.path.insert(0, str(K))
    import four_release as release
    release.clean_inputs()
    os.chdir(H)
    sys.path.insert(0, str(H))
    import fresh4 as fresh
    import guard04180
    fresh.pins()
    guard04180.guarded(H.parent)
    if label == "build":
        build(fresh)
    elif label == "join":
        join(fresh)
    else:
        shard(fresh, release, label)


if __name__ == "__main__":
    main(sys.argv[1])
