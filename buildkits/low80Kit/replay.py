"""Rebuild and replay every window comparison on 64-bit Linux."""
from array import array
from ctypes import c_int, c_void_p, sizeof
from pathlib import Path
import os
import runpy
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def main():
    if not __debug__ or sys.version_info < (3, 11):
        raise RuntimeError("Use Python 3.11 or newer with assertions enabled")
    if sys.platform != "linux" or sizeof(c_void_p) != 8 or sizeof(c_int) != 4 or array("i").itemsize != 4:
        raise RuntimeError("Requires 64-bit Linux and 32-bit C int")
    check = runpy.run_path(str(ROOT / "check.py"))
    files = check["inventory"]()
    check["check"](files)
    build = Path(tempfile.mkdtemp(prefix="window-", dir=Path.cwd())).resolve()
    print("Working directory", build, flush=True)
    for key, src in files.items():
        if key.startswith("appendix/"):
            dest = build / key
            dest.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(src, dest)
    app = build / "appendix"
    vault = app / "independent/next279/vault/algebra"
    structure = app / "agents/structure"
    flags = ["-O3", "-fPIC", "-shared", "-fsanitize=undefined", "-fno-sanitize-recover=all"]
    for name in ("reactor", "atlas", "flank"):
        subprocess.run(["g++", "-I.", "-std=c++17", *flags, name + ".cpp",
                        "-o", "lib" + name + ".so"], cwd=vault, check=True)
    subprocess.run(["gcc", *flags, "phasefast.c", "-o", "phasefast.so"],
                   cwd=structure, check=True)
    logs = build / "logs"
    logs.mkdir()
    env = dict(os.environ, UBSAN_OPTIONS="halt_on_error=1")
    for n in check["BOARDS"]:
        print("Board", n, flush=True)
        with (logs / f"{n}.log").open("xb") as output:
            subprocess.run([sys.executable, "-IBu", "check42/low80.py",
                            "--worker", "window", "--budget", "150000", str(n)],
                           cwd=app / "agents/algebra", stdout=output, env=env, check=True)
    check["check"](files, logs)


if __name__ == "__main__":
    main()
