"""Offline audit of the additional finite comparisons. Calculation is opt-in."""
import argparse
import ast
from collections import Counter
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

if not __debug__ or sys.version_info < (3,11):
    raise SystemExit("Use Python 3.11 or later with assertions enabled")

TASKS = {
    "supplement.py": (),
    "small_threshold.py": (),
    "check_rates.py": ("middleCore",),
    "check_price7.py": ("middleCore",),
    "price_links.py": (),
    "check_mixed.py": ("middleCore",),
    "check_extreme.py": (),
}
PLAN = "middleCore/agents/algebra/check42/coreplan.txt"
KEYS = {
    "manifest.tsv": "1e6967220a0d6aa24ca0940d2fb064d6094f6639a71db4771bb4ce2cdf18002b",
    "small_threshold.py": "7a1b58bd83568e66ae72ce6c2bffac9a20e33c6b493d8f0cf05d5af94ab441b1",
    "supplement.py": "f9550a5873ac5893e3f87076b02e4281a97614607b29d127d2e3f56200fa5e89",
    "check_price7.py": "21196eaa301af28ec96b505cad7d9053373fabfe6f3374247f908abeb203f261",
    "check_mixed.py": "e0f40ab5d4a46fffea9be26a7a66f3bfcb8b9ce7531a46e5acdb37fde1aaa3eb",
    "price_links.py": "5c8b59d5fff339627dcc46c9161644e27790c48fa72f16b8618c20a7f9eac9af",
    "check_rates.py": "3ff4fe79150ec0366a6be03b5688973744245ab4e0b12139a07268c890febf8a",
}
# Independent pins for exactly the imported modules and the files read as data.
MIDDLE = """
eed85dd3d5c19977bb7df0de4f068579678a9997b46ff186738ef80a31252837  agents/algebra/alder.py
bae3a75335fa59d0a093870c27e7c416efe83d94a40850ba0d9e68ce852cb498  agents/algebra/check42/coreplan.txt
cc75bd1d77eb60355eae4db5ca091433d69fbf79c3b47af1beebb9c011321952  agents/algebra/compress.py
e63a5bc53bd15e9e654f6886a44559b3506f401fd240d691dd68a75d5057c8de  agents/algebra/evergreen.py
8ee3dd9584c8891cc00b541823773212bdde310b6730d55b82b92f388c5fd2b0  agents/algebra/fabric2.py
b93c233e80c1b069bf4a05c1f731626ca941b88197b3d3f3c5f86472299dddd1  agents/algebra/gapfee7.py
65af196cb8c53ea02a7cd770d709af49352effdc3987d986387cdf5b23f0b044  agents/algebra/gridpaper.py
945aa9adf086e38b49887dc6d1ff2c48ea60ba85dfdfbdd4ce37add8a4f21ce2  agents/algebra/hullfee7.py
2ba4305a909bafb35831663fd7d1deb43add4a505ef9860c13ee3b657674e60d  agents/algebra/limb.py
f02fa15a2dc93bccf4d851c46bd9736ffefbd6a37047e5faee81b11455c30e18  agents/algebra/lower.py
8d3a47026da8587b2c6deebf20cada794f4674930494d26cb370591f1e5d5539  agents/algebra/maple72.py
98604378ff50e50a1c4789a446fa3e2f077e7ed9ebbd9542cddc6793af77b130  agents/algebra/paper31.py
afd56d3e177b440905b52fad29bd2134e36f95f18fb34fec5f0745286cc6fd48  agents/algebra/plumshape.py
ddb985e675514a26b8dc59e2330e5485c18c294441f1438693b8d68efc38bf37  agents/algebra/plus.py
3ff4d5737cce4e16ce28e6288f8354de579e9c6b9ff426dd61edfaa92ba75e15  agents/algebra/redtide.py
e8bfc417c9e746bc1692c8abe437b7c124fa4a47037f5ba9115c4dc0b3ce06a4  agents/algebra/thread31.py
e83e38a2bd21dc78b7ad51e609e3a5b9215611ea0768ce2659e7c12d9d27eed8  agents/algebra/toll.py
867baf3ed0ba624b3854208686a7f08b822b101eb2afc6c5077d8a2874e63a8b  agents/algebra/trellis.py
702b8689eaf12caa619df8f1a01f3a0ff17c74cd1ee388a0131751910056552b  agents/algebra/weldlight7.py
7663ccb9a078c1f3a5f3f415b9bff4e6d0e4e05b97cadd314c13dfc4841d64b3  agents/algebra/weldtables7.py
"""
for entry in MIDDLE.strip().splitlines():
    hash_value, relative = entry.split("  ")
    KEYS["middleCore/" + relative] = hash_value
assert len(KEYS) == 27
EXPECTED = set(KEYS) | {"check_extreme.py", "verify.py", "GUIDE.md"}


def digest(data):
    return sha256(data).hexdigest()


def validate_extreme(data):
    # Undo the two path changes and authenticate the entire arithmetic core.
    head, sep, rest = data.partition(b"\n\ndef schedule(path):")
    assert sep
    head = head.replace(b"Run with python3 -IB check_extreme.py.",
                        b"Run from review272 with python3 -IB review5/board108/check_extreme.py.")
    head = head.replace(b"BASE = Path(__file__).resolve().parent / 'middleCore/agents/algebra'",
                        b"BASE = Path(__file__).resolve().parents[2] / 'buildkits/middleCore/agents/algebra'")
    assert digest(head) == "9278438997cf62e20341e7f5b2c0ad5f360c91e7ea4e9a58a6161467b72b31a9"
    assert digest(b"def schedule(path):" + rest) == "d012fc6072bb5c8779c90db27860f2abb529c8b84090070465a33e4304771e66"
    assert b"BASE = Path(__file__).resolve().parent / 'middleCore/agents/algebra'\n" in data


def files(root, expected):
    assert root.is_dir() and not root.is_symlink()
    seen = {}
    for path in root.rglob("*"):
        name = path.relative_to(root).as_posix()
        assert not path.is_symlink(), name
        if path.is_dir():
            assert any(item.startswith(name + "/") for item in expected), name
            continue
        assert path.is_file() and name in expected, name
        seen[name] = path.read_bytes()
    assert seen.keys() == expected, expected ^ seen.keys()
    return seen


def check_plan(lines):
    # This index is derived by expanding the table in the paper, independently
    # of the schedule routine in check_extreme.py.
    rows = lines.splitlines()
    assert len(rows) == 499
    domain = set()
    for lo, hi, k, top in ((42,50,7,7),(51,59,7,8),(60,149,7,10),(66,149,8,10)):
        domain.update((n,k,t) for n in range(lo,hi+1) for t in range(10*k,10*top+4)
                      if 1 <= t%10 <= 3)
    assert len(domain)==1917
    seen = set()
    prices = set()
    omissions = Counter()
    for row in rows:
        n,k,cases,driver,*args = row.split()
        n,k = int(n), int(k)
        assert "--simple" in args
        for case in cases.split(","):
            token = n,k,int(case)
            assert token in domain and token not in seen, token
            seen.add(token)
            h,j = divmod(token[-1],10)
            if n>=120 or h==k:
                continue
            if driver=="check80/willowrun.py" and h in (9,10):
                omissions[k] += 1
            else:
                prices.add((n,k,h,j))
    assert seen==domain and omissions=={7:223,8:200}
    # Construct the comparison table independently of the driver names.
    explicit = {(n,k,h,j) for lo,hi,k,hs in (
        (51,59,7,(8,)), (60,79,7,(8,9,10)), (66,79,8,(9,10)),
        (80,119,7,(8,)))
        for n in range(lo,hi+1) for h in hs for j in (1,2,3)}
    explicit.update((n,8,9,1) for n in range(80,120))
    for ns, codes in (
        ((80,82,83),(91,101)), ((81,),(91,93,101)),
        ((85,86),(91,92,101)), ((87,91),(91,))):
        explicit.update((n,7,*divmod(code,10)) for n in ns for code in codes)
    assert len(prices)==468 and prices==explicit, prices ^ explicit
    return prices


def audit(data):
    assert data.keys() == EXPECTED | {"SHA256SUMS"}
    for path, expected in KEYS.items():
        assert digest(data[path])==expected, path
    validate_extreme(data["check_extreme.py"])
    assert data["verify.py"]==Path(__file__).read_bytes()
    expected = "".join(f"{digest(data[p])}  {p}\n" for p in sorted(EXPECTED))
    assert data["SHA256SUMS"]==expected.encode("ascii")
    lines = data["manifest.tsv"].decode("utf-8").splitlines()
    assert lines[0]=="file\targument\tproof\ttask"
    assert [line.split("\t")[:2] for line in lines[1:]]==[
        [name, " ".join(args) or "-"] for name,args in TASKS.items()]
    # Static import closure for executable modules. Other algebra files are
    # parsed for literals or a fixed set of arithmetic functions only.
    prefix = "middleCore/agents/algebra/"
    imported = set()
    todo = list(TASKS)
    while todo:
        path = todo.pop()
        if path in imported:
            continue
        imported.add(path)
        tree = ast.parse(data[path],filename=path)
        for node in ast.walk(tree):
            if isinstance(node, ast.ImportFrom):
                assert not node.level
                modules = [node.module]
            elif isinstance(node, ast.Import):
                modules = [name.name for name in node.names]
            else:
                continue
            for module in modules:
                if module.split(".")[0] not in sys.stdlib_module_names:
                    dep = prefix + module + ".py"
                    assert dep in data, dep
                    todo.append(dep)
    staged = {name for name in data if name.startswith(prefix)}
    staged -= {PLAN, *(prefix+name+".py" for name in (
        "alder","redtide","plus","toll","limb","evergreen","trellis","lower"))}
    assert staged==imported-set(TASKS), staged ^ (imported-set(TASKS))
    return check_plan(data[PLAN].decode("ascii"))


def validate_rows(lines, keys):
    assert lines[-1]=="PASS mixed prices 468 936 4"
    required = {(n,k,h,j,s) for n,k,h,j in keys for s in (2,3)}
    assert len(lines)==937
    seen = {}
    for line in lines[:-1]:
        parts = line.split()
        assert len(parts)==9 and parts[0]=="ROW"
        n,k,h,j,s,delta,saving,margin = map(int,parts[1:])
        key = n,k,h,j,s
        assert key in required and key not in seen, key
        assert saving > delta > 0 and margin == saving-delta, key
        seen[key] = (delta, saving, margin)
    assert list(seen)==sorted(required)
    assert Counter(row[4] for row in seen)=={2:468, 3:468}
    assert min(v[2] for v in seen.values())==4
    assert seen[(97,7,8,3,3)]==(46,50,4)


def validate_log(name, raw, keys, package):
    lines = raw.decode("utf-8").splitlines()
    assert lines and raw.endswith(b"\n")
    if name=="check_extreme.py":
        validate_rows(lines, keys)
    elif name=="check_mixed.py":
        assert lines.count("PASS mixed raw minima")==1
        prefix="PASS mixed BOOK72 115 20 "
        assert lines[-1].startswith(prefix)
        result = ast.literal_eval(lines[-1][len(prefix):])
        tree = ast.parse(package["middleCore/agents/algebra/alder.py"])
        value, = (ast.literal_eval(n.value) for n in tree.body if isinstance(n,ast.Assign)
                  and len(n.targets)==1 and isinstance(n.targets[0],ast.Name) and n.targets[0].id=="BOOK72")
        assert result==value and result[-1]==744
    elif name=="check_rates.py":
        assert [line for line in lines if line.startswith("PASS ")]==[
            "PASS 21 identical","PASS 32 identical"]
        assert any(line.startswith("q 21 exceptional shapes 53 regenerated ") for line in lines)
        assert any(line.startswith("q 32 exceptional shapes 137 regenerated ") for line in lines)
    elif name=="price_links.py":
        assert lines==["Verified the 121 lower bound"]
    elif name=="small_threshold.py":
        assert lines[-4:]==["Shape tables matched 16 1","Fixed-pair iterations 12997",
                            "Additional avoidance threshold 8 iterations 1526",
                            "Additional avoidance threshold 9 iterations 2753"]
    elif name=="supplement.py":
        assert lines[-1]=="Local shape, exception and gap checks passed."
        assert "Residual shape list verified for sizes 5 through 700" in lines
        assert sum(line.startswith("K q active_lengths ") for line in lines)==6
    elif name=="check_price7.py":
        expected = ["23 89 153"]
        counts = (153,143,130,114,86,61,39,20,12,4,2,0)
        prices = (219,205,198,170,149,109,88,43,36,20,15,0)
        expected.extend(f"24 {i} {a} {b}" for i,(a,b) in enumerate(zip(counts,prices),6))
        expected.extend(("Line and through maxima 118 4 191 7",
                         "Verified size-seven residual tables, support bounds and fee checks."))
        assert lines==expected
    else:
        raise ValueError(name)


def proof_log(name):
    return Path(name).stem + ".log"


def signature(package, outputs):
    rows = ["source\t" + digest(package["SHA256SUMS"])]
    rows.extend(name + "\t" + digest(outputs[proof_log(name)]) for name in TASKS)
    return ("\n".join(rows) + "\n").encode("ascii")


def check_results(folder, package, keys):
    logs = files(folder, {proof_log(name) for name in TASKS} | {"receipts.tsv"})
    assert signature(package, logs)==logs["receipts.tsv"]
    for name in TASKS:
        validate_log(name, logs[proof_log(name)], keys, package)


def calculate(root, target, package, keys):
    assert not target.is_symlink()
    target = target.resolve()
    assert target!=root and root not in target.parents
    target.mkdir(exist_ok=False)
    done = {}
    for name, arguments in TASKS.items():
        print("Checking", name, flush=True)
        args = [sys.executable, "-IBu", str(root/name), *(str(root/arg) for arg in arguments)]
        result = subprocess.run(args,cwd=root,stdin=subprocess.DEVNULL,
                                stdout=subprocess.PIPE,check=True)
        validate_log(name, result.stdout, keys, package)
        key = proof_log(name)
        with (target/key).open("xb") as stream:
            stream.write(result.stdout)
        done[key] = result.stdout
    assert files(root,EXPECTED|{"SHA256SUMS"})==package
    with (target/"receipts.tsv").open("xb") as stream:
        stream.write(signature(package,done))
    check_results(target, package, keys)
    print("Completed all seven additional comparisons")


def expect_rejection(fn, *args):
    try:
        fn(*args)
    except (AssertionError, ValueError, SyntaxError):
        return
    raise AssertionError("A negative test was accepted")


def selftest(data, keys):
    # No arithmetic code is loaded or run. All negative tests are in memory.
    for name in EXPECTED:
        subset = data.copy()
        del subset[name]
        expect_rejection(audit,subset)
    for name in ("check_mixed.py","check_extreme.py","manifest.tsv",PLAN,"SHA256SUMS"):
        altered = {**data,name:data[name]+b" "}
        expect_rejection(audit,altered)
    plan = data[PLAN].decode("ascii").splitlines()
    expect_rejection(check_plan,"\n".join([plan[0]]+plan[:-1]))
    schedule = sorted((*key,s) for key in keys for s in (2,3))
    synthetic = ["ROW " + " ".join(map(str,key)) + " 46 50 4" for key in schedule]
    synthetic.append("PASS mixed prices 468 936 4")
    validate_rows(synthetic, keys)
    expect_rejection(validate_rows, synthetic[1:], keys)
    expect_rejection(validate_rows, [synthetic[1]]+synthetic[1:], keys)
    for bad in (" 46 46 0", " 46 45 -1", " 0 4 4", " 46 50 7", " 46 47 1"):
        wrong = [synthetic[0].rsplit(" ",3)[0]+bad] + synthetic[1:]
        expect_rejection(validate_rows, wrong, keys)
    print("Inventory and validation self-tests passed. No arithmetic executed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--folder",type=Path,default=Path(__file__).parent)
    parser.add_argument("--expect",help="trusted SHA-256 digest of SHA256SUMS")
    actions = parser.add_mutually_exclusive_group()
    actions.add_argument("--audit",action="store_true",help="check files and plan only, the default")
    actions.add_argument("--self-test",action="store_true",help="include negative tests in memory")
    actions.add_argument("--run",type=Path,metavar="NEW",help="execute the seven comparisons")
    actions.add_argument("--results",type=Path,metavar="DIR",help="check a prior receipt directory")
    args = parser.parse_args()
    assert not args.folder.is_symlink()
    root = args.folder.resolve()
    package = files(root,EXPECTED|{"SHA256SUMS"})
    fingerprint = digest(package["SHA256SUMS"])
    if args.expect is not None:
        assert args.expect == fingerprint
    keys = audit(package)
    print("Matched 30 files and the 468-choice price schedule")
    print("SHA256SUMS",fingerprint)
    if args.self_test:
        selftest(package, keys)
    elif args.run is not None:
        calculate(root,args.run,package,keys)
    elif args.results is not None:
        check_results(args.results,package,keys)
        print("Matched seven receipts without repeating their calculations")
    else:
        print("Inventory only. No arithmetic executed.")


if __name__ == "__main__":
    main()
