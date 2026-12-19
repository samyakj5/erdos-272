"""Apply the release's four-point record readers to the saved GitHub output.

Run python3 -ISB examples/read_four_ci.py from a checkout. No search, compiler
or network is required. All log contents stay in memory. The Python readers
come from the pinned four-point sources in this checkout.
"""
from __future__ import annotations

from collections import Counter
from pathlib import Path
import runpy
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parent
KIT = ROOT / "buildkits/fourKit"
PACKET = KIT / "agents/structure/four_packet"


def readers():
    source = runpy.run_path(str(HERE / "replay_ci/records.py"))
    require = source["require"]
    inventory = source["parse"]((ROOT / "FILES.json").read_bytes())["files"]
    inputs = {p: v for p, v in inventory.items() if p.startswith("buildkits/")}
    require(len(inputs) == 20477 and source["sha"](source["encoded"](inputs)) == source["SOURCE"],
            "Release input inventory")
    remaining = {p for p in inputs if p.startswith("buildkits/fourKit/")}
    require(KIT.resolve() == KIT, "Unexpected source location")
    for path in KIT.rglob("*"):
        require(not path.is_symlink(), "Unexpected link")
        if path.is_dir():
            continue
        label = path.relative_to(ROOT).as_posix()
        require(label in remaining, "Unexpected file " + label)
        digest, size, part = inputs[label]
        require(part is None and path.stat().st_size == size and source["digest"](path) == digest, label)
        remaining.remove(label)
    require(not remaining, "Incomplete four-point sources")
    sys.path.insert(0, str(PACKET))
    import replay
    import strict4
    require(replay.H == PACKET and Path(strict4.__file__).resolve() == PACKET / "strict4.py",
            "Reader path")
    return replay, strict4


class SavedLog:
    """The record checkers use only the read_text method of a file."""

    def __init__(self, code, raw):
        self.code = code
        self.body = raw.decode("utf-8")

    def read_text(self):
        return self.body

    def __repr__(self):
        return self.code


def guard_inputs(info, require):
    """Check the exact overlay, archived observation and eleven-arm call."""
    path = PACKET / "guard04180.py"
    g = runpy.run_path(str(path))
    require(info["code"] == "04180" and info["job_argv"] == list(g["ARGV"])
            and info["input_checksums"] == g["EXPECTED"], "Guard arguments")
    for name, digest in g["EXPECTED"].items():
        require(g["digest"](PACKET / name) == digest, name)
    driver = (PACKET.parent / "range390.py").read_bytes()
    adjusted = driver.replace(b"if o<11 and 3*o<n:", b"if o<11 and 3*o+1<n:")
    require(info["overlay"] == g["digest"](path)
            and info["driver"] == g["ORIG"] == g["sha"](driver)
            and info["guarded_driver"] == g["GUARD"] == g["sha"](adjusted)
            and info["observation"] == g["digest"](PACKET.parent / "j23_31o10.log"),
            "Guard source or reference mismatch")


def records(pieces, report, comparison):
    logs = {}
    for label, packet in pieces.items():
        if label.startswith("part-"):
            for name, data in packet.items():
                if name.endswith(".log"):
                    comparison["add"](logs, name[:-4], data)
    comparison["add"](logs, "04180", report["04180.log"])
    meta = comparison["load"](report["04180.json"])
    comparison["require"](meta["inputs"]["code"] == "04180" and meta["returncode"] == 0
                          and meta["result"] == comparison["sha"](logs["04180"]), "Guard output")
    return logs


def inspect(logs, jobs, replay, strict, comparison):
    require = comparison["require"]
    require(len(jobs) == len(logs) == 9814 and {job.code for job in jobs} == set(logs), "Worklist")
    count = Counter()
    for job in jobs:
        log = SavedLog(job.code, logs[job.code])
        try:
            replay.check(job, log)
            strict.compare(job, log.read_text().splitlines(), KIT)
        except Exception as exc:
            raise ValueError(f"Invalid receipt {job.code} ({job.family})") from exc
        count[job.family] += 1
    return count


def main():
    comparison = runpy.run_path(str(HERE / "compare_numerical_ci.py"))
    checks = comparison["TOOLS"]
    path = checks["FOLDER"] / "four.zip"
    record = checks["load"](path.with_suffix(".json").read_bytes())
    checks["verify"]("four", record)
    checks["verify_bundle"](path, record)
    pieces = comparison["packets"]("four", record, path)
    report = pieces.pop("four-report")
    comparison["four"](pieces, report, record["audit_lines"])
    replay, strict = readers()
    logs = records(pieces, report, comparison)
    guard_inputs(comparison["load"](report["04180.json"])["inputs"], comparison["require"])
    count = inspect(logs, replay.schedule(), replay, strict, comparison)
    print("Accepted", sum(count.values()), "saved four-point logs in", len(count), "driver families.")
    print("This checks the recorded outputs. It does not rerun searches or prove the input bounds.")


if __name__ == "__main__":
    main()
