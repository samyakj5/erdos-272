"""Replay the two smallest avoidance cases, anchored prices and supplements offline."""
from argparse import ArgumentParser
from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import os
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
EXTRA = "cf51226a9697e1772b175a41e459930e8bcc64f31feae01aad70ad6e73ddae1e"
FILES = """b97a8173c99be28e3700750ffef2f0f535b7eae69f69e5a120d73abc022032a7  coveKit/Cascade.go
d6903568b9f56df2679b83cf3f4ed1467b4b64ebf8b1d78b3f2547caa59f419a  coveKit/Harbour.go
28fd09113d53bc1643c7477aeb105e76b152faf2a70c6feccc90b7bcfe801000  coveKit/Petal10.go
a1886af70a7e0468ee0b33a3159ffe35f737eff4ad9827fda6af10c1c8782ce3  coveKit/Three.go
8dcbf1eabc47c796bac32692314222d65033269a268b358f804a7ebf994a0719  coveKit/Weighted.go
ec12694853f87e93cd2be2f89a4dda708ed3ff805eb10b3d8f1c7c1d61caabe7  coveKit/Window.go
03f0dc1169d2160eaacf5202b176f20e57c85a67b4283f23c74c007fe5d082e7  coveKit/count.py
e272a5f6bc958541da90dc058f355b58cfa376dacde0b9c400f7daf83fd5631b  coveKit/cove/barrier.go
35c38aa166f1270f01f644d1e53e32e4a03e03012197b365336785620aa529f8  coveKit/cove/board.go
4a096f81b216a78e59e378d173eafa43d6396b8228df7434befca68720fa84a2  coveKit/cove/check.go
6e3e763e614c931085480f31f53d3aa40bba627db7c0143018ffb23688498df5  coveKit/cove/contact.go
910bc5ff10054d6c694b65e54c6735996a2cafc9f5c5ba1932cc81e7c56e8662  coveKit/cove/corrections.go
8871753143458253cfd384c9a225233b07f90b04ae6258d75b5befdb22676d92  coveKit/cove/marks.go
c971039e53fe9ced11057b664e495f362bbdba74f71eff8bbb4189150a4bf73d  coveKit/cove/profile.go
f919737fde25a5fc57e1112ce80b08bb6080f7cea098b28404df3dcfd0b0fe28  coveKit/cove/support.go
e1d86cf571869304fa91546ee08ffcae48422dcb380af072191188e5e28cca25  coveKit/cove/witness.go
537290bff3db16735f375127d9df9590d499aed0fe3c6b611c75b48fc42a4b73  coveKit/long.py
a3efd4fd3f614df7a61c57f03239c00e27ef1b201a1e70546608bb1550a25dec  coveKit/prices.py
035ab2a3aab84f4dc99986b26db2b03063f1a59faf122ef28865a1445c900420  coveKit/regular.py
a19edd70a3999cb711451c4cf016bfa2f4bc44d960d7c18ad5cce9316a1567fe  coveKit/run_small.py
6e2ab008608366d96070e391e46aa79247599d6f667e9911cef585dccea3fa43  coveKit/verify.py
b1a6eb667bb39df300a9a764fc7e774cff6861000f4d470bf3de334f35c58d53  pricesPair/check_tables.py
7ae20868c341a221dd48ed0597c3d8b7629ec8d05880d2fcd4a67327bcb39f85  pricesPair/pairproof/cover.py
5d02c2da3a1360c9a1d9ab68f817464121ed1ff2d7dfe068131a71367bd10b4f  pricesPair/pairproof/fixed_pair.py
1afa475b719f7a18c1e57740c5dd30cc003cd179124a48ac53e524effa93e725  pricesPair/pairproof/fixed_pair59.py
0ad54c1cac8ce079e4b306af4371e84f082c1d5011bbe4e0e89d7a6eca320726  pricesPair/pairproof/fixed_pair69.py
af0fc62e9261d98cd502c3ccb3ec72b3064a0408b7fc9d518c8ecba7430a1704  prices69/check69.py"""


def copy_input(stage, name, digest):
    src = ROOT / name
    if src.resolve() != src or not src.is_file():
        raise ValueError("Missing or linked input " + name)
    data = src.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError("Input digest mismatch " + name)
    dst = stage / name
    dst.parent.mkdir(exist_ok=True, parents=True)
    with dst.open("xb") as f:
        f.write(data)
    return data


def stage_inputs(stage):
    for row in FILES.splitlines():
        digest, name = row.split("  ")
        copy_input(stage, name, digest)
    data = copy_input(stage, "additionalChecks/SHA256SUMS", EXTRA)
    for row in data.decode("ascii").splitlines():
        digest, name = row.split("  ")
        copy_input(stage, "additionalChecks/" + name, digest)
    # The 69 driver loads two siblings. These are identical to the pairproof files.
    for name in ("cover.py", "fixed_pair69.py"):
        (stage / "prices69" / name).write_bytes(
            (stage / "pricesPair" / "pairproof" / name).read_bytes())


def main():
    if not __debug__ or sys.version_info < (3, 11) or sys.maxsize < 2**63 - 1:
        raise SystemExit("Use 64-bit Python 3.11 or newer with assertions enabled")
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new output directory")
    parser.add_argument("-j", type=int, default=1, help="workers for the small-board cases")
    args = parser.parse_args()
    if args.j < 1:
        parser.error("worker count must be positive")
    out = args.output.absolute()
    out.mkdir(exist_ok=False)
    env = dict(os.environ, GOTOOLCHAIN="local", GOPROXY="off", GOSUMDB="off",
               GOWORK="off", GOENV="off", GOFLAGS="", CGO_ENABLED="0")
    with TemporaryDirectory() as folder:
        stage = Path(folder).resolve()
        stage_inputs(stage)

        def run(label, package, script, final, *arguments):
            print("Checking", label, flush=True)
            flags = "-ISBu" if package == "pricesPair" else "-IBu"
            proc = subprocess.run([sys.executable, flags, script, *arguments],
                                  cwd=stage / package, env=env, stdout=subprocess.PIPE,
                                  stdin=subprocess.DEVNULL, check=True)
            rows = proc.stdout.decode("utf-8").splitlines()
            if not rows or rows[-1] != final:
                raise ValueError("Incomplete output for " + label)
            with (out / (label + ".txt")).open("xb") as f:
                f.write(proc.stdout)
            print(final, flush=True)

        def extra(label, final, *arguments):
            run(label, "additionalChecks", "verify.py", final, "--expect", EXTRA, *arguments)

        extra("inventory", "Inventory and validation self-tests passed. No arithmetic executed.",
              "--self-test")
        run("pair-sources", "pricesPair", "check_tables.py",
            "Source pins and imports verified. No table was calculated.", "preflight")
        for n in ("53", "59"):
            run("pair-" + n, "pricesPair", "check_tables.py",
                "PASS anchored and list prices " + n, n)
        run("pair-69", "prices69", "check69.py",
            "PASS anchored price at B=4 and list costs through 69")
        extra("additional-run", "Completed all seven additional comparisons",
              "--run", out / "additional")
        extra("additional-check", "Matched seven receipts without repeating their calculations",
              "--results", out / "additional")
        run("cove", "coveKit", "verify.py", "Checks passed",
            "--save", out / "cove", "-j", str(args.j))
    print("PASS cove, anchored prices 53/59/69 and seven supplements")


if __name__ == "__main__":
    main()
