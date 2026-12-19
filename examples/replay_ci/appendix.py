"""Appendix B. Use the released label selector, then both unfiltered readers."""
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from records import (BASE, ENV, K, PY, digest, exact_packets, inventory_of, pack, put,
                     require, start, summary, unpack)

KIT = K / "replay79"
COMMAND = KIT / "replay.py"
SUPPORT = K / "proofN61"
FRESH = BASE / "fresh"
REPORT = BASE / "checked"
SHARDS = [f"range-{i:02}" for i in range(12)]
AUX = ["connected.txt", "fieldshapes.txt", "scalar7.log", "scalar8.log"]
STEPS = ["counts", "support", "auxiliary"]
PRE = ["Recorded 660 comparisons, 11071785 boxes and the separate margin 10685.",
       "61:5051 strict replacement verified, checked4=1143, 117691 boxes."]
END = ["Checked 684 fresh output files with 11071785 boxes.",
       "Matched all 660 comparisons including the margin calculation."]
INDEPENDENT = "PASS 660/660 schedule and support checks, full replay receipts matched."
CHECKS = ["Verified the exceptional allowances at 5, 6 and 7.",
          "Verified 61 roots, 312 primitive patterns, 58 and 144 positive weights. Maximum fees 75 and 140.",
          "PASS 312 primitive signed patterns, 104 positive, maximum total fee 66",
          "Verified 7 33 entries.", "Verified 8 36 entries."]


def read(name):
    return (REPORT / (name + ".out")).read_text().splitlines()


def phase(name, *args):
    command = [*PY, *args]
    print("Running", name, *command[:5], flush=True)
    out = REPORT / (name + ".out")
    err = REPORT / (name + ".err")
    with out.open("xb") as a, err.open("xb") as b:
        proc = subprocess.run(command, stdin=subprocess.DEVNULL, stdout=a, stderr=b,
                              env=dict(ENV, RUNNER_TEMP=str(BASE), LC_ALL="C", UBSAN_OPTIONS="halt_on_error=1"))
    if proc.returncode or (name != "auxiliary" and err.stat().st_size):
        print(out.read_text()[-1400:], err.read_text()[-1800:], flush=True)
        proc.check_returncode()
        raise ValueError("unexpected diagnostics in " + name)
    return read(name)


def prepare():
    verify = runpy.run_path(str(K / "verify79.py"))
    verify["verify_sources"]()
    api = runpy.run_path(str(COMMAND))
    rows, profiles = api["check"]()
    require(len({r.label for r in rows}) == len(rows) == 684, "domain")
    bins = dict.fromkeys(SHARDS, 0)
    labels = {}
    # Balance the estimated load. A single serial calculation per runner
    # keeps the larger board-61 comparisons from competing for memory.
    for r in sorted(rows, key=lambda r: (-r.boxes, r.label)):
        slot = min(SHARDS, key=bins.get)
        bins[slot] += max(1, r.boxes)
        labels[r.label] = slot
    sets = {s: [r for r in rows if labels[r.label] == s] for s in SHARDS}
    require(all(sets.values()) and Counter(r.label for group in sets.values() for r in group) ==
            Counter(r.label for r in rows), "not a partition")
    return verify, api, profiles, sets


def names(r):
    return r.label.replace(":", "-") + ".log"


def check_trace(label, rows):
    n = len(rows)
    count = sum(r.boxes for r in rows)
    expected = PRE + [f"{i} {n} {r.label} {r.worker}" for i, r in enumerate(rows, 1)]
    expected.append(f"Checked {n} fresh output files with {count} boxes.")
    require(read(label) == expected and (REPORT / (label + ".err")).stat().st_size == 0, label)
    print(label, expected[-1])


def subset(label, rows, profiles):
    phase(label, COMMAND, "run", FRESH, *[r.label for r in rows])
    check_trace(label, rows)
    for profile in {"support" if r.worker == "ten" else r.profile for r in rows}:
        for name, src in profiles[profile].items():
            require(digest(FRESH / profile / name) == digest(src), name)
    files = inventory_of(FRESH / "logs")
    require(set(files) == {names(r) for r in rows}, "incomplete logs or pending file")
    for r in rows:
        r.receipt(files[names(r)].read_text())
    files.update(inventory_of(REPORT))
    pack(label, files)


def check_aux():
    require(read("counts") == ["k 5 D 6 counts by support size 1 3 8 0",
                               "k 6 D 12 counts by support size 1 3 8 18"], "counts")
    require(len(read("support")) == 3 and read("support")[-1] == "PASS", "short supports")
    for step in STEPS[:2]:
        require(not (REPORT / (step + ".err")).read_bytes(), step)
    require(re.fullmatch(rb"(tested [1-9][0-9]* primitive candidates, retained 312 signed patterns\n){2}",
                         (REPORT / "auxiliary.err").read_bytes()), "diagnostics")
    rows = read("auxiliary")
    for line in CHECKS:
        require(rows.count(line) == 1, line)
        print(line)


def support():
    phase("counts", SUPPORT / "support_counts.py")
    phase("support", SUPPORT / "check_support.py")
    phase("auxiliary", Path(__file__).resolve(), "internal-aux")
    check_aux()
    files = inventory_of(REPORT)
    files.update({name: FRESH / "support" / name for name in AUX})
    pack("support", files)


def join(profiles, sets):
    exact_packets([*SHARDS, "support"])
    for tag, tree in profiles.items():
        for name, src in tree.items():
            put(FRESH / tag / name, src.read_bytes())
    received = BASE / "inputs"
    logs = FRESH / "logs"
    for label, rows in sets.items():
        packet = received / label
        trace = [label + suffix for suffix in (".out", ".err")]
        unpack(label, packet, expected=trace + [names(r) for r in rows])
        for f in trace:
            put(REPORT / f, (packet / f).read_bytes())
        check_trace(label, rows)
        for r in rows:
            f = packet / names(r)
            r.receipt(f.read_text())
            put(logs / f.name, f.read_bytes())
    require(len(inventory_of(logs)) == 684, "incomplete reassembly")
    packet = received / "support"
    required = [s + suffix for s in STEPS for suffix in (".out", ".err")]
    unpack("support", packet, expected=required + AUX)
    for name in required:
        put(REPORT / name, (packet / name).read_bytes())
    for name in AUX:
        put(FRESH / "support" / name, (packet / name).read_bytes())
    check_aux()
    audit = phase("audit", COMMAND, "audit", FRESH)
    require(audit == PRE + END, "full audit")
    independent = phase("independent", K / "check660.py", KIT, "--fresh", FRESH)
    require(independent.count(INDEPENDENT) == 1, "second reader")
    print(*END, *independent, sep="\n")
    files = inventory_of(REPORT)
    files.update({"logs/" + n: p for n, p in inventory_of(logs).items()})
    files.update({"support/" + n: FRESH / "support" / n for n in AUX})
    pack("appendix-report", files)
    summary("## Appendix B calculations passed\n\n"
            "Both full readers accepted 684 fresh files for 660 comparisons on 60–79. "
            "The computations covered 11,071,785 boxes. The direct board-61 margin is 10,685. "
            "The separate reader verifies outputs, domains and support arithmetic. "
            "It cannot independently certify every internal search step.")


def main(label):
    if label == "internal-aux":
        api = runpy.run_path(str(COMMAND))
        _, profiles = api["check"]()
        d = FRESH / "support"
        api["build"](d, profiles["support"], {})
        api["auxiliary"](d)
        return
    require(label in ["support", "join", *SHARDS], label)
    start()
    REPORT.mkdir()
    verify, api, profiles, subsets = prepare()
    if label == "join":
        join(profiles, subsets)
    elif label == "support":
        support()
    else:
        subset(label, subsets[label], profiles)
    verify["verify_sources"]()


if __name__ == "__main__":
    main(sys.argv[1])
