"""Run the direct 150..299 checks from a clean sibling directory upper150/.
Use CPython 3.11+ with -IBu. Go 1.21+ must already be available locally.
"""
from hashlib import sha256
from pathlib import Path
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent / "upper150"
MANIFEST = "bdcfb2ab05d608e27405647f8a9faceea765fd51f4ce4756a71366a33c6efaca"
GAP = [
    "threshold 11 rate 80 mixed 24 integral pairs 774",
    "threshold 12 rate 97 mixed 38 integral pairs 1402",
    "threshold 13 rate 120 mixed 42 integral pairs 1674",
    "Printed and computed gap lists and pooled tail inequalities agree.",
]
FEE = ["Max J_2 on 299 7 at gaps [30, 60]", "Max doubled-list top three sum 21"]
PHASES = {
    "tables": "window prices nextcheck strong",
    "small": "scalar short highwindow sixhigh lowfive",
    "high": "descents short",
    "contacts": "structural",
    "special": "block11 dual12 split13 split14",
}


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def inventory():
    require(ROOT.is_dir() and not ROOT.is_symlink(), "missing clean upper150 directory")
    found = set()
    for p in ROOT.rglob("*"):
        require(not p.is_symlink(), "symlink in upper150")
        if not p.is_dir():
            require(p.is_file(), "nonregular input")
            found.add(p.relative_to(ROOT).as_posix())
    raw = (ROOT / "SHA256SUMS").read_bytes()
    require(sha256(raw).hexdigest() == MANIFEST, "wrong upper150 edition")
    expected = {"SHA256SUMS"}
    for line in raw.decode("ascii").splitlines():
        digest, fname = line.split("  ", 1)
        require(fname in found and fname not in expected, "missing or duplicate " + fname)
        require(sha256((ROOT / fname).read_bytes()).hexdigest() == digest, fname)
        expected.add(fname)
    require(len(expected) == 795 and expected == found, "unexpected upper150 contents")


def run(*args):
    env = dict(os.environ, GOENV="off", GOWORK="off", GOFLAGS="", GOPROXY="off",
               GOSUMDB="off", GOTOOLCHAIN="local", GO111MODULE="off", CGO_ENABLED="0",
               GOMAXPROCS="1", GOTELEMETRY="off")
    print("Checking", *args, flush=True)
    proc = subprocess.run([sys.executable, "-IBu", *args], cwd=ROOT, env=env,
                          stdout=subprocess.PIPE)
    sys.stdout.buffer.write(proc.stdout)
    sys.stdout.buffer.flush()
    proc.check_returncode()
    return proc.stdout.decode("utf-8").splitlines()


def main():
    require(sys.version_info >= (3, 11) and __debug__, "use CPython 3.11+, assertions enabled")
    require(len(sys.argv) == 1, "no arguments expected")
    inventory()
    require(run("gaps.py") == GAP, "gap comparison")
    require(run("proof/large/minima/scalar/fee.py") == FEE, "fee comparison")
    for phase, receipts in PHASES.items():
        lines = run("replay.py", phase)
        require(lines.count("SHA-256 matched 794 files") == 1, phase + " inventory")
        expected = ["Matched " + name + ".log" for name in receipts.split()]
        require([s for s in lines if s.startswith("Matched ")] == expected, phase + " comparisons")
        require(lines[-1:] == ["Completed " + phase], phase + " completion")
        if phase == "tables":
            require(all(lines.count(s) == 1 for s in GAP), "gap repetition")
            require(lines[-2] == "Size 11 with longest core 6 at price 95 passed.", "last price")
        elif phase == "small":
            require(lines.count("PASS 1950 distinct indexed alternatives, reconstructed all targets over 9294 boxes") == 1,
                    "highwindow coverage")
            require(lines.count("PASS index union 1073990 + 2206 = 1076196") == 1, "window index")
        elif phase == "special":
            start = lines.index("Running independent/assembled150/structure/eleven.py 169 186")
            passed = [s for s in lines[start:] if s.startswith("Passed ")]
            require([int(s.split()[1]) for s in passed] == [*range(169, 187), *range(210, 258)],
                    "special boards")
            require(any(s.startswith("Passed 253 567 ") for s in passed), "corrected twelve")
    print("Passed upper150 direct checks only")


if __name__ == "__main__":
    main()
