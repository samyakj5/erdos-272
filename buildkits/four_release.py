"""Run from the directory containing this file, fourKit.sha256 and fourKit/.
Use python3 -IBu four_release.py run --workers 4, or use the separate common action.
"""
import argparse
import ast
import hashlib
import os
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
KIT = ROOT / "fourKit"
H = KIT / "agents/structure/four_packet"
PIN = "0f6ac434244f2b626d5d305862c7e8b62531664f5919fc3ad830108bc98388a3"

# Keep a progress event intact even when several worker threads print at once.
# The original edition3.main still builds and runs the full schedule.
SERIALIZE_PRINT = """
from pathlib import Path
import sys, threading
sys.argv[0] = str(Path.cwd() / 'edition3.py')
sys.path.insert(0, str(Path.cwd()))
import edition3
lock = threading.Lock()
def event(*args, **kwargs):
    with lock:
        print(*args, **kwargs)
edition3.replay.print = event
edition3.main()
"""

def clean_inputs():
    manifest = ROOT / "fourKit.sha256"
    assert manifest.resolve(strict=True) == manifest
    data = manifest.read_bytes()
    assert hashlib.sha256(data).hexdigest() == PIN
    expected = set()
    for line in data.decode().splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        assert KIT in path.parents and path.resolve(strict=True) == path and path.is_file()
        assert path not in expected and hashlib.sha256(path.read_bytes()).hexdigest() == digest, name
        expected.add(path)
    assert len(expected) == 7285
    for path in KIT.rglob("*"):
        assert not path.is_symlink() and (path.is_dir() or path in expected), path

def run(workers):
    sys.path.insert(0, str(H))
    import fresh4
    original = fresh4.command
    dispatches = []
    def command(*args, save=None):
        if args[:2] != ("edition3.py", "run"):
            return original(*args, save=save)
        assert args == ("edition3.py", "run", "--workers", workers, "--out", "fresh4")
        assert save == H / "fresh4-traces/progress.out" and not dispatches
        dispatches.append(args)
        with save.open("xb") as stream:
            subprocess.run([sys.executable, "-IBu", "-c", SERIALIZE_PRINT,
                            *map(str, args[1:])], cwd=H, stdout=stream, check=True)
    fresh4.command = command
    sys.argv = [str(H / "fresh4.py"), "run", "--workers", str(workers)]
    fresh4.main()
    assert len(dispatches) == 1

def common():
    tasks = boxes = 0
    for n in range(70, 182):
        count = 21 if n < 150 else 24
        output = subprocess.run([sys.executable, "-IBu", "common_python4.py", str(n), str(n)],
                                cwd=H, stdout=subprocess.PIPE, check=True).stdout.decode("ascii")
        print(output, end="", flush=True)
        row, total = [s for s in output.splitlines() if s.startswith("PASS ")]
        prefix = f"PASS {n} {count} same {count} "
        end = f"PASS all {n} {n} runs {count} different box paths 0 "
        assert row.startswith(prefix) and total.startswith(end)
        value = ast.literal_eval(row[len(prefix):])["boxes"]
        assert type(value) is int and value >= 0 and value == ast.literal_eval(total[len(end):])["boxes"]
        boxes += value
        tasks += count
    assert (tasks, boxes) == (2448, 222876)
    print("PASS independent common comparison, 2448 runs, 222876 boxes, 0 different paths")

def main():
    if not (__debug__ and sys.version_info >= (3, 11) and sys.flags.isolated and sys.dont_write_bytecode):
        raise SystemExit("Use python3 -IBu with Python 3.11 or later")
    parser = argparse.ArgumentParser(description=__doc__)
    actions = parser.add_subparsers(dest="action", required=True)
    actions.add_parser("run").add_argument("--workers", type=int, default=1)
    actions.add_parser("common")
    args = parser.parse_args()
    assert ROOT == Path.cwd() and not any(c.isspace() for c in str(H))
    assert sys.platform == "linux" and os.uname().machine == "x86_64"
    for key in tuple(os.environ):
        if key.startswith("PYTHON"):
            del os.environ[key]
    os.environ["PYTHONNOUSERSITE"] = "1"
    clean_inputs()
    os.chdir(H)
    if args.action == "common":
        common()
    else:
        assert 1 <= args.workers <= 64
        run(args.workers)

if __name__ == "__main__":
    main()
