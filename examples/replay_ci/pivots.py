"""Sharded lower and upper pivots for avoidance size six (groups 13 and 14).

At the join, use the original serial audits, substituting only the storage
and transport of outputs from the distributed subprocesses.
"""
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import os
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from batches import Results, Task, assign, execute
from records import (BASE, ENV, K, digest, exact_packets, inventory_of, pack, require,
                     run, start, summary)

PRE = K / "k6PreKit"
AREA = BASE / "pivots"
NATIVE = AREA / "native"
EXTRA = AREA / "supplement"
MASK = AREA / "independent-shapes.txt"
LOW = [f"lower-{i:02}" for i in range(4)]
HIGH = [f"ordinary-{i:02}" for i in range(7)]
SUPP = [f"extra-{i:02}" for i in range(3)]
ENV14 = dict(ENV, CXX="g++", CHECKFLAGS="-fsanitize=undefined -fno-sanitize-recover=all",
             UBSAN_OPTIONS="halt_on_error=1:print_stacktrace=1")


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def pre_driver():
    original = sys.argv
    try:
        sys.argv = [str(PRE / "run_pre6.py")]
        return load("pre", PRE / "run_pre6.py")
    finally:
        sys.argv = original


def lower(d):
    tasks, costs = [], {}
    for kind, lo, hi in [("short", 31, 34), ("split", 35, 53)]:
        for n, p in d.audit.keys(lo, hi):
            name = f"{kind}/{n}_{p}.log"
            args = ([d.files["short6/cedrus.py"], f"{n}:{p}:1:0:26000000"] if kind == "short"
                    else [d.files["six/verify.py"], f"{n}:10:{p}"])
            tasks.append(Task(name, PRE, tuple(d.python + args)))
            # Old durations control the allocation only.
            line = d.files["receipts/" + name].read_text().splitlines()[-1]
            costs[name] = round(1000 * float(line.split()[-1])) if line.startswith("PASS ") else 1
    require(len(tasks) == 489, "wrong lower plan")
    return assign(tasks, LOW, costs)


def do_lower(d, label):
    tasks = lower(d)[label]
    d.out.mkdir()
    for folder in ("short6", "six"):
        d.call(["sh", d.files[folder + "/build.sh"]])

    def check(t, path):
        require(d.normalized(path) == d.normalized(d.files["receipts/" + t.name]), t.name)

    execute(label, tasks, env=d.env, validate=check)
    require(d.audit.verify_hashes() == d.files, "changed input")


def join_lower(d):
    bins = lower(d)
    results = Results(bins)
    original = d.call

    def receive(command, log=None, merge=False):
        # The unsharded part runs both rank programs, shapes, tariffs, bills,
        # short-pivot verification, and the full section-by-section sums.
        if not log or not log.startswith(("short/", "split/")):
            return original(command, log, merge)
        results.take(Task(log, PRE, tuple(command), merge), d.out / log)

    d.call = receive
    try:
        d.main()
    finally:
        d.call = original
    return results.complete()


def prepare_upper():
    AREA.mkdir()
    p = load("upper_pivots", K / "pivot710.py")
    p.sources(K, AREA)
    a = p.load(EXTRA / "audit.py")
    m = p.load(NATIVE / "audit710.py")
    raw = (NATIVE / "ledger.tsv").read_bytes()
    plan = m.parse(raw)
    require(list(plan) == a.all_keys() and all(m.describe(k) == a.required(k) for k in plan),
            "upper domain")
    chosen = {k for k, item in plan.items() if item}
    require(chosen == a.read_ledger(raw) and len(chosen) == 705 and
            set(plan) - chosen == p.SIX - {p.BOTH}, "upper partition")
    tasks = [Task(m.filename(k), NATIVE / "solvers" / plan[k][0],
                  tuple(p.PYTHON + ["sound.py", a.key(k)]), True) for k in plan if k in chosen]
    bins = assign(tasks, HIGH)
    b, c = p.load(EXTRA / "audit45.py"), p.load(EXTRA / "audit9.py")
    special = []

    def add(tag, program, params, roots=None):
        args = p.PYTHON + ["review3/" + program + ".py", *map(str, params), "--shapes", MASK]
        if roots is not None:
            args += ["--roots", *map(str, roots)]
        special.append(Task(tag + ".log", EXTRA, tuple(args)))

    for k in a.TARGETS:
        add(a.stem(k), "shortcut43/shortcut43", [k[0], k[3]])
    add(b.PREFIX, "extend45/extend45", [45, 19], range(42))
    add(b.REPAIR, "extendAll/extendAll", [45, 19], range(42, 45))
    for n, k in c.KEYS.items():
        for tail in (False, True):
            add(c.name(n, tail), "extendAll/tariff", [n, k[3], 9], c.roots(n, tail))
    require(len(special) == 9, "root segments")
    bins.update(assign(special, SUPP))
    return p, a, m, plan, bins


def do_upper(label):
    p, a, m, plan, bins = prepare_upper()
    tasks = bins[label]
    if label in SUPP:
        exe = AREA / "shape_check"
        run(["g++", "-O3", "-std=c++17", "rank/shape_check.cpp", "-o", exe], cwd=EXTRA,
            env=ENV14)
        run([exe], cwd=EXTRA, log=MASK, env=ENV14)
        require(digest(MASK) == a.SHAPES, "root masks")
        execute(label, tasks, env=ENV14, workers=3)
    else:
        lookup = {m.filename(k): k for k, item in plan.items() if item}

        def compile_variant(folder):
            run(["sh", "build.sh"], cwd=folder, env=ENV14)

        def validate(task, path):
            k = lookup[task.name]
            v, _, reference, _ = plan[k]
            m.check_log(path, k, v, digest(path), reference)

        with ThreadPoolExecutor(3) as pool:
            list(pool.map(compile_variant, sorted({t.cwd for t in tasks})))
        execute(label, tasks, env=ENV14, validate=validate)


def join_upper():
    p, a, m, plan, bins = prepare_upper()
    result = Results(bins)
    original = p.run

    def receive(cwd, out, args, combined=False):
        # Recompute fee tables, Penthouse and shape masks on the joining
        # machine. Each distributed step must match a call in the original
        # validator, including its directory, all arguments and stderr mode.
        if out.name in {"independent-shapes.txt", "penthouse5.log", "cover59.log", "fixedpair59.log"}:
            return original(cwd, out, args, combined)
        require(out.parent == AREA, str(out))
        raw, code = result.take(Task(out.name, cwd, tuple(args), combined), out)
        return raw, f"{code}\n".encode("ascii")

    p.run = receive
    try:
        extra = p.supplements(EXTRA, AREA, a)
        ordinary = p.ordinary(NATIVE, AREA, a)
    finally:
        p.run = original
    union = ordinary | extra
    require(ordinary & extra == {p.BOTH} and union == set(a.all_keys()), "union or overlap")
    require(Counter(k[4] for k in union) == {6: 539, 7: 171}, "minimum counts")
    print("CHECKED union 710 nominal inputs, 705 ordinary plus 6 supplements minus 1 overlap")
    return result.complete()


def main(label):
    start()
    # Keep the launch environment used in the released calculation.
    destination = os.environ.get("GITHUB_STEP_SUMMARY")
    os.environ.clear()
    os.environ.update(ENV)
    if label in LOW:
        do_lower(pre_driver(), label)
    elif label in HIGH + SUPP:
        os.environ.update(ENV14)
        do_upper(label)
    else:
        require(label == "join", label)
        exact_packets(LOW + HIGH + SUPP)
        d = pre_driver()
        journals = join_lower(d)
        os.environ.update(ENV14)
        journals.update(join_upper())
        logs = {"lower/" + n: path for n, path in inventory_of(d.out).items() if n != "shape"}
        logs.update({"upper/" + p.name: p for p in AREA.iterdir() if p.suffix in {".log", ".txt"}})
        pack("pivots-report", {**journals, **logs})
        if destination:
            os.environ["GITHUB_STEP_SUMMARY"] = destination
        summary("## Pivots at size six passed\n\n"
                "Lower schedule: 66 common-pair, 423 rank, and 423 short-or-split pivots. "
                "Upper schedule: 705 ordinary and 6 supplemental inputs, with exactly one overlap "
                "at board 46, pivot 19. The union has 710 inputs. "
                "The logical reductions to these comparisons are separate.")


if __name__ == "__main__":
    main(sys.argv[1])
