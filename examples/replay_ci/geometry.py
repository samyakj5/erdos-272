"""Public, sharded replays of the geometry and the 21-point certificate.

All worker commands run released arithmetic drivers. The join consumes the
actual stdout rows in source order and verifies each against the release.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import runpy
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from records import (BASE, ENV, K, PY, ROOT, STRICT, digest, exact_packets, inventory_of,
                     pack, put, require, run, start, summary, unpack)

BASE21 = "https://github.com/samyakj5/erdos-272/releases/download/v3.7.2/"
DATA = {
    "erdos-272-n21-01.tar": ["a43e9de07af9f8fe20b07e16279f1d1db00bf07166d9407eae412efd0a4e309e", 555345920],
    "erdos-272-n21-02.tar": ["f696d011e727953f09fe623b1202bc64b736d915f7b25090ce4d849826cf918c", 485713920],
}
SMALL = [
    "PASS n=21 size=216 23220 witness intersections, 791 ordinary roots, 3016 tail cases, "
    "386629 nodes and 94147979 classes in the main proof. Root 166 passed separately.",
    "PASS 38 fresh native checks and the arithmetic audit",
    "PASS n=21 and the common-pair cases for n=22,23,24",
]
PRICE = "PASS cove, anchored prices 53/59/69 and seven supplements"
THRESHOLDS = ["Fixed-pair iterations 12997", "Additional avoidance threshold 8 iterations 1526",
              "Additional avoidance threshold 9 iterations 2753"]
MIXED = ["COMMON5 RECORDS 760ed7d667ba06166fc06e5af42a7db78688257acbdcabd6fa7971c131795f95",
         "COMMON5 COMPLETE 41 boards 20599 boxes"]
UPPER = "PASS upper geometry 256 groups, 8994 primary codes, 13260783 boxes"
UP = K / "native150"
LD = dict(ENV, LD_LIBRARY_PATH=str(UP / "independent/assembled150/algebra"))
MID = K / "middleCore"
ALG = BASE / "middle" / "agents/algebra"
META = {"core": (499, 1917, 5869948), "nine": (296, 531, 587866)}
LOWER = ["middle-%02d" % i for i in range(6)]
HIGHER = ["upper-%02d" % i for i in range(8)]
SINGLE = ["small", "prices", "mixed"]
LABELS = SINGLE + ["selected"] + LOWER + HIGHER
CHECKED = BASE / "checked"


def lines(p):
    return p.read_text().splitlines()


def verify_one(label, root):
    rows = lines(root / (label + ".txt"))
    if label == "small":
        require(all(rows.count(x) == 1 for x in SMALL) and rows[-2:] == SMALL[-2:], "certificate")
        print(*SMALL, sep="\n")
    if label == "prices":
        require(rows[-1] == PRICE and lines(root / "threshold.txt")[-3:] == THRESHOLDS, label)
        print(PRICE, *THRESHOLDS, sep="\n")
    if label == "mixed":
        require(rows[-2:] == MIXED, label)
        print(*MIXED, sep="\n")


def supplemental(label, inventory):
    out = BASE / (label + ".txt")
    data = {out.name: out}
    if label == "small":
        verify = runpy.run_path(str(ROOT / "verify.py"))
        files, assets = verify["inventory"]()
        require(inventory["files"] == files, "inventory changed")
        for name, spec in DATA.items():
            require(assets[name] == spec, name)
            dst = BASE / name
            run(["curl", "-q", "--proto", "=https", "--proto-redir", "=https", "--location",
                 "--retry", "4", "--fail", "--show-error", "--silent", "--max-time", "1400",
                 "--output", dst, BASE21 + name])
            verify["verify_file"](dst, *spec)
            print("SHA-256", name, spec[0])
            verify["unpack"](files, dst, name)
        verify["check"](files, set(DATA))
        run(["go", "version"])
        run([*PY, K / "replay21_24.py"], log=out)
    elif label == "prices":
        dest = BASE / "pairs"
        run(["go", "version"])
        run([*STRICT, K / "run_pairs.py", dest, "-j", "4"], log=out)
        data["threshold.txt"] = dest / "additional/small_threshold.log"
        put(BASE / "threshold.txt", data["threshold.txt"].read_bytes())
    else:
        require(label == "mixed", label)
        run([*PY, K / "mixed/replay.py"], log=out)
    verify_one(label, BASE)
    pack(label, data)


def middle_source():
    files = {"SHA256SUMS": MID / "SHA256SUMS"}
    for row in lines(files["SHA256SUMS"]):
        _, n = row.split("  ")
        require(n not in files and (MID / n).resolve().is_relative_to(MID), n)
        files[n] = MID / n
    return files


def check_plans():
    api = runpy.run_path(str(MID / "verify.py"))
    files = middle_source()
    records = api["audit"](files)
    plans = {}
    for tag, (n, choices, count) in META.items():
        rows, expected = records[tag]
        require((len(rows), expected, sum(int(row.split()[-1]) for row in rows)) ==
                (n, choices, count), tag)
        plans[tag] = rows
    return plans, api["SEL"]


def work_lists(rows):
    # Index and domain come from the release plan. The prior box totals
    # are used for allocation only. All these boxes are recomputed below.
    costs = {}
    for tag in META:
        for i, row in enumerate(rows[tag], 1):
            costs[tag, i] = int(row.split()[-1])
    bins = [dict(core=[], nine=[]) for _ in range(4 * len(LOWER))]
    load = [0] * len(bins)
    for (tag, i), cost in sorted(costs.items(), key=lambda kv: (-kv[1], kv[0])):
        b = load.index(min(load))
        bins[b][tag].append(i)
        load[b] += cost
    for tag, (n, _, _) in META.items():
        require(sorted(i for b in bins for i in b[tag]) == list(range(1, n + 1)), tag)
        for b in bins:
            b[tag].sort()
    return bins


def expected_lines(records, ids):
    rows = [records[i-1] for i in ids]
    count = sum(len(row.split()[4].split(",")) for row in rows)
    return rows + [f"Recomputed {len(rows)} invocations covering {count} choices"]


def middle_files(label, bins):
    if label == "selected":
        return {"selected.txt": None}
    b = LOWER.index(label)
    return {f"{tag}-{i:02}.txt": (tag, bins[i][tag])
            for i in range(b, len(bins), len(LOWER)) for tag in META if bins[i][tag]}


def verify_middle(label, root, plans, sel):
    entries = middle_files(label, work_lists(plans))
    got = {}
    for name, task in entries.items():
        rows = lines(root / name)
        if task is None:
            require(rows[-1] == f"Regenerated {len(sel)} tests" and len(sel) == 42 and
                    [line.split()[:3] for line in rows[:-1]] ==
                    [line.split()[:3] for line in lines(MID / "prices.txt")], "selected prices")
        else:
            tag, ids = task
            require(rows == expected_lines(plans[tag], ids), name)
            for i, row in zip(ids, rows[:-1], strict=True):
                require((tag, i) not in got, "duplicate row")
                got[tag, i] = row
        print(name, rows[-1])
    return got


def build():
    run(["sha256sum", "--strict", "--quiet", "-c", "middleCore.sha256"], cwd=K)
    run([*PY, MID / "verify.py"], cwd=MID)
    for name, path in middle_source().items():
        put(BASE / "middle" / name, path.read_bytes())
    for tag in META:
        run(["bash", f"check42/{tag}build.sh"], cwd=ALG)
    prep = BASE / "prepare.txt"
    run([*PY, K / "phase150QA/prepare.py", K / "upper150", UP], env=LD, log=prep)
    require(lines(prep)[-1] == "Local native comparisons passed", "native comparison")
    print(lines(prep)[-1])
    data = {"prepare.txt": prep}
    for prefix, folder in (("middle", BASE / "middle"), ("native150", UP)):
        files = inventory_of(folder)
        print(prefix, "files", len(files), "compiled", sum(n.endswith(".so") for n in files))
        data.update({prefix + "/" + n: p for n, p in files.items()})
    pin = pack("tools", data)
    with open(os.environ["GITHUB_OUTPUT"], "a") as stream:
        print("sha256=" + pin, file=stream)


def restore():
    pin = os.environ["TOOLS_SHA256"]
    require(re.fullmatch("[a-f0-9]{64}", pin), "missing toolbox digest")
    unpack("tools", BASE, pin=pin)
    require(lines(BASE / "prepare.txt")[-1] == "Local native comparisons passed", "native tests")
    for name, p in middle_source().items():
        require(digest(BASE / "middle" / name) == digest(p), name)
    require(not UP.exists(), "nonempty native destination")
    for name, path in inventory_of(BASE / "native150").items():
        put(UP / name, path.read_bytes())


def middle(label):
    plans, sel = check_plans()
    files = middle_files(label, work_lists(plans))

    def execute(item):
        name, task = item
        driver, ids = ("price", sel) if task is None else task
        run([sys.executable, "-Bu", f"check42/{driver}play.py", "--rerun", "--line",
             *map(str, ids)], cwd=ALG, log=BASE / name)

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(execute, files.items()))
    verify_middle(label, BASE, plans, sel)
    pack(label, {name: BASE / name for name in files})


def upper_plan():
    output = BASE / "upper-plan.txt"
    n = 4 * len(HIGHER)
    run([*PY, K / "upper_groups.py", "plan", "--parts", str(n)], log=output)
    rows = lines(output)
    require(rows[-1] == "Selected 256 groups covering 5298 early and 3696 late primary codes"
            and len(rows) == 257, "upper plan")
    result = {}
    for i, row in enumerate(rows[:-1]):
        slot, rank, name, mode = row.split()
        require(int(slot) == i % n and name not in result and
                mode == ("fast" if name in {"L0903", "L2890", "L2895"} else "python"), row)
        result[name] = int(slot)
    return result


def upper_names(plan, label):
    return {name + ext for name, i in plan.items() if i % len(HIGHER) == HIGHER.index(label)
            for ext in (".json", ".log")}


def upper(label):
    plan = upper_plan()
    dest = BASE / "upper"
    dest.mkdir()
    n = 4 * len(HIGHER)

    def execute(i):
        run([*PY, K / "upper_groups.py", "run", "--out", dest, "--part", str(i),
             "--parts", str(n)], env=LD)

    with ThreadPoolExecutor(4) as pool:
        list(pool.map(execute, range(HIGHER.index(label), n, len(HIGHER))))
    files = inventory_of(dest)
    require(set(files) == upper_names(plan, label), "incomplete upper geometry")
    pack(label, files)


def join():
    exact_packets(["tools", *LABELS])
    restore()
    CHECKED.mkdir()
    for label in SINGLE:
        files = [label + ".txt"] + (["threshold.txt"] if label == "prices" else [])
        unpack(label, CHECKED, expected=files)
        verify_one(label, CHECKED)
    plans, sel = check_plans()
    bins = work_lists(plans)
    fresh = {}
    for label in ["selected", *LOWER]:
        unpack(label, CHECKED, expected=middle_files(label, bins))
        new = verify_middle(label, CHECKED, plans, sel)
        require(not (fresh.keys() & new.keys()), "overlapping results")
        fresh.update(new)
    require(set(fresh) == {(tag, i) for tag, (n, _, _) in META.items() for i in range(1, n+1)},
            "incomplete schedule")
    run([sys.executable, "-Bu", "check42/priceplay.py", "--read", CHECKED / "selected.txt",
         "--line", *map(str, sel)], cwd=ALG)
    for tag, (n, choices, boxes) in META.items():
        ordered = [fresh[tag, i] for i in range(1, n+1)]
        require(ordered == plans[tag], "order or counts")
        logs = sorted(CHECKED.glob(tag + "-*.txt"))
        run([sys.executable, "-Bu", f"check42/{tag}play.py", "--read", *logs], cwd=ALG)
        print("PASS", tag, len(ordered), "invocations covering", choices, "choices and", boxes, "boxes")
    print("Both plans and all selected arithmetic checks reproduced (distributed)")
    plan = upper_plan()
    for label in HIGHER:
        unpack(label, CHECKED / "upper", expected=upper_names(plan, label))
    upper_log = CHECKED / "upper-check.txt"
    run([*PY, K / "upper_groups.py", "check", "--out", CHECKED / "upper"], env=LD, log=upper_log)
    require(lines(upper_log)[-1] == UPPER, "upper geometry")
    print(UPPER)
    put(CHECKED / "upper-plan.txt", (BASE / "upper-plan.txt").read_bytes())
    put(CHECKED / "prepare.txt", (BASE / "prepare.txt").read_bytes())
    pack("geometry-report", inventory_of(CHECKED))
    summary("## Certificate and geometric calculations passed\n\n"
            "* N = 21, including root 166, and the common-pair checks for 22–24.\n"
            "* Anchored prices, seven supplements, 42 selected tests and the common five-set comparison.\n"
            "* Middle geometry: 499 + 296 invocations, 1,917 + 531 choices, 5,869,948 + 587,866 boxes.\n"
            "* Upper geometry: 256 groups, 8,994 primary codes, 13,260,783 boxes.\n\n"
            "This is computational evidence. The paper reductions are separate.")


def main(label):
    require(label in ["build", "join", *LABELS], label)
    inventory = start()
    if label == "build":
        build()
    elif label == "join":
        join()
    elif label in SINGLE:
        supplemental(label, inventory)
    else:
        restore()
        if label in HIGHER:
            upper(label)
        else:
            middle(label)


if __name__ == "__main__":
    main(sys.argv[1])
