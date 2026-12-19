"""Recompute the weighted triples, endpoint checks and size-five ledgers."""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from batches import Results, Task, assign, execute
from records import (BASE, K, PY, digest, exact_packets, inventory_of, pack, parse, put,
                     require, run, sha, start, summary, unpack)

FIVE = K / "k5Kit"
ARTICLE = FIVE / "article"
REED = K / "reedKit"
PORT = K / "porticoKit"
OUT = FIVE / "new-run"
BOOK = OUT / "article/receipts"
BASES = [f"base-{i:02}" for i in range(6)]
PAPER = [f"article-{i:02}" for i in range(6)]
PARTS = ["endpoints", "triples", *BASES, *PAPER]
CAP = (51, 8, 25)
BOARDS = (37, 48, 59)
ENDPOINTS = PORT / "mid56/agents/algebra/check42"
CLEAN = {"PATH": os.environ["PATH"], "LC_ALL": "C"}
PORT_LOGS = ["direct.log", "compare.log", "locate.log", "reserve.log",
             "endpoints.log", "endpoint_orig.log", "endpoint_crosscheck.log"]
SWEEPS = ["fullcastle 54 recomputed", "portico5 16 recomputed", "penthouse5 42 recomputed",
          "PASS correct domains and positive margins at the asserted thresholds."]
TRIPLES = ["arithmetic.txt", "exception.txt", "provenance.json", *[f"{n}.log" for n in range(25, 31)]]


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def drivers():
    d = load("clean_five", K / "clean_five.py")
    for kit in d.manifests:
        d.check_inputs(kit)
    for p in (PORT / "replay", REED / "fresh", OUT, FIVE / "ledger-run.txt"):
        require(not p.exists(), str(p))
    return d, load("ledger", FIVE / "ledger5.py"), load("article5", ARTICLE / "replay.py")


def port_check(folder):
    for name in PORT_LOGS:
        require(digest(folder / name) == digest(PORT / "portico" / name), name)
    for n in BOARDS:
        f = f"pairs{n}.tsv"
        require(digest(folder / f) == digest(ENDPOINTS / f), f)
    require((folder / "sweeps.txt").read_text().splitlines() == SWEEPS, "sweeps")
    print("Portico 54 + 16 and Penthouse 42 passed")
    print("PASS size-six endpoints 37 48 59")


def portico(d):
    d.portico()
    out = PORT / "replay"
    for name in PORT_LOGS[:4]:
        require(digest(out / name) == digest(PORT / "portico" / name), name)
    for script in ("endpoints", "endpoint_orig", "endpoint_crosscheck"):
        orig = script == "endpoint_orig"
        args = [*PY, ENDPOINTS / (script + ".py"), *(map(str, BOARDS) if orig else [])]
        run(args, cwd=out if orig else PORT, log=out / (script + ".log"), env=CLEAN)
    port_check(out)
    pack("endpoints", {name: p for name, p in inventory_of(out).items() if name != "window"})


def weighted_check(folder):
    driver = load("weighted", REED / "replay.py")
    info = parse((folder / "provenance.json").read_bytes())
    require(info["manifest_sha256"] == driver.check_package() and info["build_exit"] == 0,
            "triple build")
    steps = info["steps"]
    require(len(steps) == 7 and all(row["exit"] == 0 for row in steps), "board or refinement failure")
    tests = []
    for n, row in zip(driver.BOARDS, steps[:6], strict=True):
        data = (folder / f"{n}.log").read_bytes()
        raw = driver.normalize(data)
        require(row["arguments"] == ["fresh/ledger", str(n)] and row["stdout_sha256"] == sha(data)
                and row["normalized_sha256"] == sha(raw)
                and raw == (REED / "expected" / f"{n}.txt").read_bytes(), str(n))
        for line in raw.decode("ascii").splitlines():
            if line.startswith("TEST "):
                board, c, p, t, level = map(int, line.split()[1:6])
                require(board == n and t == 4 and level == (2 if (n, c, p) == (30, 13, 13) else 1),
                        line)
                tests.append((n, c, p))
    expected = {(n, c, p) for n in range(25, 31) for c in range((n+1)//2) for p in range(n)}
    require(len(tests) == 2318 and set(tests) == expected, "weighted domain")
    exception = folder / "exception.txt"
    text = exception.read_text().splitlines()
    require(steps[-1]["stdout_sha256"] == digest(exception) and
            steps[-1]["python_arguments"] == ["-IB", "audit/check_level.py", "--refine"] and
            "range 0 3113 stride 1 refining True" in text and
            "tested branches passed in range 0 3113 stride 1" in text and
            digest(folder / "arithmetic.txt") == info["arithmetic_sha256"], "refinement")
    print("PASS weighted triples, 2318 inputs including the independent refinement at 30 13 13")


def triples():
    out = BASE / "weighted.txt"
    run([*PY, "replay.py", "--replay", "fresh"], cwd=REED, log=out, env=CLEAN)
    require(out.read_text().splitlines()[-1] == "Full numerical replay and independent exception check passed",
            "weighted replay")
    weighted_check(REED / "fresh")
    pack("triples", {**{name: REED / "fresh" / name for name in TRIPLES}, out.name: out})


def primary(m):
    selected = m.checkstack5.selection(FIVE / "fivestack.json")
    tasks = [Task(f"{tag}/{key}.log", FIVE / sub, (*PY, script, key))
             for tag, key, sub, script in m.entries(selected)]
    require(len(tasks) == 1106, "primary count")
    return assign(tasks, BASES)


def ordinary(m, label):
    tasks = primary(m)[label]
    for folder in sorted({t.cwd for t in tasks}):
        run(["sh", "build.sh"], cwd=folder, env=CLEAN)
    execute(label, tasks, env=CLEAN)


def output_key(letter, key):
    method = "D" if letter == "B" and key == CAP else letter
    return method + "/" + "_".join(map(str, key)) + ".log"


def article_plan(a):
    jobs = [(letter, k) for letter in "ABL" for k in a.tasks(letter)]
    files = [output_key(letter, k) for letter, k in jobs]
    require(len(jobs) == len(set(jobs)) == len(set(files)) == 935 and
            Counter(f[0] for f in files) == {"A": 275, "B": 274, "D": 1, "L": 385}, "article domain")
    return {label: jobs[i::len(PAPER)] for i, label in enumerate(PAPER)}


def check_article(a, tasks, folder):
    for letter, k in tasks:
        name = output_key(letter, k)
        a.decode(k, name[0], (folder / name).read_text("ascii"))


def article(a, label):
    tasks = article_plan(a)[label]
    for letter in sorted({v for v, _ in tasks} | ({"D"} if ("B", CAP) in tasks else set())):
        run(["sh", "build.sh"], cwd=ARTICLE / letter, env=CLEAN)
    book = BASE / label
    # Use the release routine including its B-to-D fallback. A miss, a
    # missing fallback or a replacement at any other key cannot pass.
    with ThreadPoolExecutor(4) as pool:
        futures = [pool.submit(a.compute, book, letter, k) for letter, k in tasks]
        for future in futures:
            future.result()
    files = inventory_of(book)
    require(set(files) == {output_key(letter, k) for letter, k in tasks}, "article receipts")
    check_article(a, tasks, book)
    pack(label, files)


def audit_ledger(d):
    # clean_five.five_rows checks all counts, trial totals, margins and
    # special counters. Run its ledger reader in full audit mode on the
    # freshly assembled tree, without starting a second serial computation.
    original = d.run
    calls = []

    def audit(cwd, args, save=None):
        require(cwd == FIVE and args == d.py + ["ledger5.py", "--run", "new-run", "--penthouse",
                "../porticoKit/portico/penthouse5.log"] and not calls and save == FIVE / "ledger-run.txt",
                "unexpected ledger command")
        calls.append(1)
        return original(cwd, [*d.py, "ledger5.py", "--audit", *args[len(d.py)+2:]], save)

    d.run = audit
    try:
        d.five_rows()
    finally:
        d.run = original
    require(calls == [1], "missing audit")
    report = (FIVE / "ledger-run.txt").read_text().splitlines()
    print(*report, sep="\n")


def join(d, m, a):
    exact_packets(PARTS)
    port = BASE / "endpoint-evidence"
    unpack("endpoints", port, expected=[*PORT_LOGS, "sweeps.txt", *[f"pairs{n}.tsv" for n in BOARDS]])
    port_check(port)
    reed = BASE / "weighted-evidence"
    unpack("triples", reed, expected=["weighted.txt", *TRIPLES])
    weighted_check(reed)
    bins = primary(m)
    results = Results(bins)
    for group in bins.values():
        for t in group:
            results.take(t, OUT / "results" / t.name)
    journals = results.complete()
    for label, tasks in article_plan(a).items():
        unpack(label, BOOK, expected=[output_key(letter, k) for letter, k in tasks])
        check_article(a, tasks, BOOK)
    audit_ledger(d)
    print("PASS Portico, Penthouse, weighted triples and size-five ledger")
    data = {**journals, "ledger-audit.txt": FIVE / "ledger-run.txt"}
    for name, folder in (("endpoints", port), ("triples", reed), ("ledger", OUT)):
        data.update({name + "/" + key: source for key, source in inventory_of(folder).items()})
    pack("five-report", data)
    summary("## Size-five calculations and size-six endpoint checks passed\n\n"
            "2,318 weighted comparisons, 1,106 primary and 935 article records. "
            "The sole fallback was D at (51, 8, 25). Minimum margins for A, B/D and L "
            "were 58, 69 and 29. The endpoints at 37, 48 and 59 passed separately.\n\n"
            "These are the finite checks for the stated reductions.")


def main(label):
    start()
    d, m, a = drivers()
    if label == "endpoints":
        portico(d)
    elif label == "triples":
        triples()
    elif label in BASES:
        ordinary(m, label)
    elif label in PAPER:
        # The original article routine invokes the solvers with its own environment.
        os.environ.clear()
        os.environ.update(CLEAN)
        article(a, label)
    elif label == "join":
        join(d, m, a)
    else:
        raise ValueError(label)


if __name__ == "__main__":
    main(sys.argv[1])
