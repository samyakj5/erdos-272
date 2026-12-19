"""Compare distributed outputs to the original logged schedules without running a solver.

This is a cross-check of reported work and counts. For example, a box count
does not reveal the justification for each individual discard.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import io
from pathlib import Path
import re
import runpy
import zipfile

HERE = Path(__file__).resolve().parent
TOOLS = runpy.run_path(str(HERE / "check_numerical_ci.py"))
LOGS = HERE.parent / "docs/logs"
load, require, sha = (TOOLS[k] for k in ("load", "require", "sha"))


def old(name):
    return (LOGS / (name + ".txt")).read_text(encoding="utf-8").splitlines()


def text(contents, name):
    return contents[name].decode("utf-8").splitlines()


def add(rows, key, value):
    require(key not in rows, "Repeated " + str(key))
    rows[key] = value


def packets(key, record, path):
    """Use only checked text files in memory. Never extract or execute an archive."""
    result = {}
    with zipfile.ZipFile(path) as z:
        for j in record["jobs"]:
            lab = j["label"]
            if lab in ("native", "tools"):
                continue
            data = z.read(j["artifact"]["name"] + ".zip")
            raw = TOOLS["verify_bytes"](data, j, record["run"])
            with zipfile.ZipFile(io.BytesIO(raw)) as p:
                files = {n: p.read(n) for n in p.namelist() if n != "receipt.json"}
            add(result, lab, files)
    return result


def joined(pieces, report, prefixes, generated):
    """Compare each shard file with the copy consumed by the final audit."""
    used = {}
    for label, files in pieces.items():
        part = label.split("-")[0]
        for name, content in files.items():
            archive_name = ("" if name.startswith("steps-") else prefixes[part]) + name
            add(used, archive_name, label)
            require(report[archive_name] == content, archive_name)
        journal = "steps-" + label + ".json"
        if journal in files:
            calls = load(files[journal])
            require(Counter(row["name"] for row in calls) ==
                    Counter(set(files) - {journal}), journal)
            for row in calls:
                require(row["code"] == 0 and row["stdout"] == sha(files[row["name"]]), journal)
    require(set(report) - used.keys() == set(generated), "Missing or unexpected joined files")


def five(pieces, report, lines):
    joined(pieces, report, dict(base="ledger/results/", article="ledger/article/receipts/",
                                endpoints="endpoints/", triples="triples/"), {"ledger-audit.txt"})
    primary, article, summary = [], [], []
    for row in old("12-ledger"):
        if row.startswith("Checking "):
            _, method, label = row.split()
            primary.append(method + "/" + label + ".log")
        elif row.startswith("PASS "):
            _, method, label = row.split()
            article.append(method + "/" + label.replace(":", "_") + ".log")
        else:
            summary.append(row)
    for part, wanted, total in (("base", primary, 1106), ("article", article, 935)):
        actual = [n for p, files in pieces.items() if p.startswith(part + "-")
                  for n in files if not n.startswith("steps-")]
        require(Counter(actual) == Counter(wanted) and len(set(actual)) == len(wanted) == total, part)
    require([n for n in article if n.startswith("D/")] == ["D/51_8_25.log"], "Special entry")
    require(summary == text(report, "ledger-audit.txt"), "Ledger totals or margins")
    print("Size five matched 1,106 primary entries, 935 further entries and the full audit summary.")


def pivots(pieces, report, lines):
    joined(pieces, report, dict(lower="lower/", ordinary="upper/", extra="upper/"),
           {"lower/direct.log", "lower/rank.log", "lower/shapes.txt", "upper/cover59.log",
            "upper/fixedpair59.log", "upper/independent-shapes.txt", "upper/penthouse5.log"})
    for name, count in (("lower", 489), ("ordinary", 705), ("extra", 9)):
        files = [n for k, group in pieces.items() if k.startswith(name + "-")
                 for n in group if not n.startswith("steps-")]
        require(len(files) == len(set(files)) == count, name)
    for group, message in (
        ("13", "PASS 66 common-pair pivots, 423 rank pivots, 423 short-or-split pivots"),
        ("14", "CHECKED union 710 nominal inputs, 705 ordinary plus 6 supplements minus 1 overlap")
    ):
        require(message in old(group) and message in lines, group)
    print("Pivots matched 489 lower calls, 705 ordinary calls, nine segments and the union of 710.")


def geometry(pieces, report, lines):
    joined(pieces, report, dict(small="", mixed="", selected="", prices="", middle="", upper="upper/"),
           {"prepare.txt", "upper-check.txt", "upper-plan.txt"})
    for group, lab in (("02", "small"), ("03", "prices"), ("06", "mixed")):
        def status(rows):
            return Counter(s for s in rows if s.startswith(("PASS ", "COMMON5 ")))
        expected = status(old(group))
        require(expected and status(text(report, lab + ".txt")) == expected, group)
    def prices(rows):
        result = []
        for row in rows:
            if not row.startswith("PASS "):
                continue
            fields = row.split()
            timers = [fields.pop(3)]
            if fields[2] in {"check42/castle11.py", "check42/castle12.py", "check42/castle69.py"}:
                timers.append(fields.pop())
            require(all(re.fullmatch(r"\d+(?:\.\d+)?", t) for t in timers), "Elapsed time")
            result.append(fields)
        require(len(result) == 42, "Selected price tests")
        return result

    require(prices(text(report, "selected.txt")) == prices(old("05-prices")), "Price comparisons")
    for tag, calls, choices, total in (("core", 499, 1917, 5869948), ("nine", 296, 531, 587866)):
        prior = old("05-" + tag)
        found = {}
        for name in report:
            if name.startswith(tag + "-"):
                for row in text(report, name)[:-1]:
                    add(found, int(row.split()[1]), row)
        require(len(found) == calls and [found[i + 1] for i in range(calls)] == prior[:calls], tag)
        require(sum(len(s.split()[-2].split(",")) for s in found.values()) == choices and
                sum(int(s.split()[-1]) for s in found.values()) == total, tag)
    # The published plan prints a single slot. CI prints the same list in
    # the same order but routes its rows round-robin over 32 slots.
    schedule = text(report, "upper-plan.txt")
    prior = old("09")[1:258]
    require(len(schedule) == len(prior) == 257 and schedule[-1] == prior[-1], "Upper plan size")
    planned = set()
    for i, (new, old_row) in enumerate(zip(schedule[:-1], prior[:-1], strict=True)):
        slot, rank, key, method = new.split()
        require(slot == str(i % 32) and ["0", rank, key, method] == old_row.split()
                and key not in planned, "Upper worklist " + str(i))
        planned.add(key)
    expected = {}
    for band in range(8):
        rows = old(f"09-band{band}")
        require(len(rows) == 64, "Upper band")
        for label, counts in zip(rows[::2], rows[1::2], strict=True):
            m = re.fullmatch(r"Validated 1 groups \{'[a-z]+': (\d+)\}", counts)
            require(label.startswith("Checking ") and m, counts)
            add(expected, label.split()[1], int(m[1]))
    observed = {}
    for name, data in report.items():
        if name.startswith("upper/") and name.endswith(".json"):
            key, _, _, pin, boxes = load(data)
            require(name == "upper/" + key + ".json" and sha(report[name[:-5] + ".log"]) == pin, key)
            add(observed, key, boxes)
    require(set(observed) == planned and observed == expected and len(observed) == 256
            and sum(observed.values()) == 13260783,
            "Upper counts")
    print("Certificate and supporting pass lines matched, along with 42 price tests,")
    print("795 middle geometry calls and 256 upper geometry assignments and counts.")


def appendix(pieces, report, lines):
    schedules = {}
    for label, packet in pieces.items():
        for name, content in packet.items():
            dst = name
            if name.endswith(".log") or name.endswith(".txt"):
                dst = ("support/" if label == "support" else "logs/") + name
            add(schedules, dst, label)
            require(report[dst] == content, dst)
    require(set(report) - schedules.keys() == {"audit.out", "audit.err", "independent.out", "independent.err"},
            "Incomplete Appendix B assembly")
    root = HERE.parent / "buildkits/replay79"
    plan = (root / "plan.tsv").read_text().splitlines()[1:]
    bench = (root / "records.txt").read_text().splitlines()
    groups, names, boxes = defaultdict(list), {}, 0
    for row, original in zip(plan, bench, strict=True):
        n, k, h, j, worker, _, lo, hi, count, target, _ = row.split()
        index = (n, k, h, j) = tuple(map(int, (n, k, h, j)))
        label = f"{n}-{k}{h:02}{j}" + ("" if lo == "-" else f"-{lo}-{hi}") + ".log"
        add(names, label, worker)
        groups[index].append(None if lo == "-" else (int(lo), int(hi)))
        rows = text(report, "logs/" + label)
        if index == (61, 6, 10, 1):
            require(original in rows and "margin 10685" in original and target == "10685", label)
            continue
        prefix, values = original.split("{", 1)
        require(prefix.endswith(" " + count + " "), label)
        result = [s for s in rows if s.startswith(prefix)]
        require(len(result) == 1, label)
        elapsed, current = result[0][len(prefix):].split(" ", 1)
        require(re.fullmatch(r"\d+(?:\.\d{1,3})?", elapsed) and current == "{" + values, label)
        boxes += int(count)
    require(len(names) == 684 and boxes == 11071785 and
            set(names) == {n[5:] for n in schedules if n.startswith("logs/")}, "File coverage")
    require(set(groups) == {(n, k, h, j) for n in range(60, 80) for k in (5, 6)
                            for h in range(k, 11) for j in (1, 2, 3)}, "Comparison domain")
    for index, parts in groups.items():
        if index in {(61, 6, h, 1) for h in (6, 7, 8)}:
            require([i for a, b in sorted(parts) for i in range(a, b + 1)] == list(range(62)), index)
        else:
            require(parts == [None], index)
    print("Appendix B matched 660 comparisons, all 684 logs, 11,071,785 boxes and the direct margin.")


def four(pieces, report, lines):
    starts, done, log_hashes = [], [], {}
    for lab, packet in pieces.items():
        if lab.startswith("part-"):
            trace = text(packet, lab + ".txt")
            starts.extend(s for s in trace if s.startswith("START "))
            done.extend(s.split()[1] for s in trace if s.startswith("DONE "))
            for n, raw in packet.items():
                if n.endswith(".log"):
                    add(log_hashes, n[:-4], sha(raw))
    expected = [s for s in old("10-progress") if s.startswith("START ")]
    require(Counter(starts) == Counter(expected) and len(starts) == 9813, "Scheduled arguments")
    require(Counter(done) == Counter(x.split()[1] for x in starts) == Counter(log_hashes.keys()),
            "Ordinary receipts")
    add(log_hashes, "04180", sha(report["04180.log"]))
    entries = [s.split() for s in text(report, "index.tsv")]
    require(len(entries) == len(log_hashes) == 9814 and {r[1]: r[-1] for r in entries} == log_hashes,
            "New receipt index")
    require([r[:-1] for r in entries] == [s.split()[:-1] for s in old("10-index")], "Original index")
    common, spark = text(pieces["common"], "common.txt"), text(pieces["spark"], "spark.txt")
    require(len(common) == 225 and common == old("10")[1:226], "Common comparison")
    require(len(spark) == 7296 and spark == old("11")[1:7297], "Guarded placements")
    print("Four points matched 9,813 commands, all 9,814 index entries, the common check and 7,295 placements.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("keys", nargs="*", help="Defaults to the saved groups")
    selected = parser.parse_args().keys or TOOLS["PUBLISHED"]
    actions = dict(five=five, pivots=pivots, geometry=geometry, appendix=appendix, four=four)
    require(set(selected) <= set(TOOLS["PUBLISHED"]) and len(set(selected)) == len(selected),
            "Unknown or duplicate group")
    for key in selected:
        folder = TOOLS["FOLDER"]
        record = load((folder / (key + ".json")).read_bytes())
        path = folder / (key + ".zip")
        TOOLS["verify"](key, record)
        TOOLS["verify_bundle"](path, record)
        pieces = packets(key, record, path)
        report = pieces.pop(key + "-report")
        actions[key](pieces, report, record["audit_lines"])
    print("Compared recorded evidence. No solver was run and no proof of the counting rules is assumed.")


if __name__ == "__main__":
    main()
