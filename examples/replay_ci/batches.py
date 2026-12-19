"""Run disjoint lists of release commands and bind raw stdout to each call."""
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
import math
from pathlib import Path
import subprocess
import sys
import time

from records import (BASE, ENV, ROOT, digest, encoded, inventory_of, pack, parse,
                     put, require, safe, sha, unpack)


def location(value):
    s = str(value)
    if s == sys.executable:
        return "<python3>"
    for folder, prefix in [(ROOT, "<root>"), (BASE, "<temp>")]:
        if s == str(folder) or s.startswith(str(folder) + "/"):
            return prefix + s[len(str(folder)):]
    return s


@dataclass(frozen=True)
class Task:
    name: str
    cwd: Path
    args: tuple
    merge: bool = False

    def signature(self):
        return dict(name=safe(self.name), cwd=location(self.cwd),
                    argv=list(map(location, self.args)), merge=self.merge)


def plan(tasks):
    tasks = list(tasks)
    mapping = {safe(t.name): t for t in tasks}
    require(tasks and len(mapping) == len(tasks), "empty or duplicate assignments")
    return mapping


def assign(tasks, labels, weight=None):
    """Deterministic exhaustive partition. Weights influence runtime only."""
    ordered = list(plan(tasks).values())
    bins = {label: [] for label in labels}
    require(len(bins) == len(labels) and all(bins), "invalid labels")
    if weight is None:
        for label, bucket in bins.items():
            bucket.extend(ordered[labels.index(label)::len(labels)])
    else:
        total = dict.fromkeys(labels, 0)
        for item in sorted(ordered, key=lambda t: (-weight[t.name], t.name)):
            target = min(labels, key=total.get)
            bins[target].append(item)
            total[target] += max(1, weight[item.name])
    require(all(bins.values()) and plan(t for b in bins.values() for t in b) == plan(ordered),
            "allocation does not cover the schedule exactly")
    return bins


def execute(label, tasks, *, env=ENV, workers=4, validate=None, quiet_stderr=False):
    """One and only one successful child per assigned command. No resume path."""
    batch = plan(tasks)
    dest = BASE / "raw" / label
    dest.mkdir(parents=True)
    print("Computing", label, len(batch), "commands on", workers, "workers", flush=True)

    def one(task):
        out = dest / task.name
        out.parent.mkdir(parents=True, exist_ok=True)
        t = time.monotonic()
        with out.open("xb") as stream:
            proc = subprocess.run(task.args, cwd=task.cwd, env=env, stdin=subprocess.DEVNULL,
                                  stdout=stream, stderr=subprocess.STDOUT if task.merge else subprocess.PIPE)
        seconds = time.monotonic() - t
        if proc.returncode or proc.stderr:
            print(task.name, "exit", proc.returncode, (proc.stderr or b"")[-1000:], flush=True)
        if proc.returncode:
            print(out.read_bytes()[-1400:], flush=True)
            proc.check_returncode()
        require(not (quiet_stderr and proc.stderr), "diagnostics " + task.name)
        if validate:
            validate(task, out)
        print("PASS", task.name, "seconds", round(seconds, 3), flush=True)
        return dict(task.signature(), seconds=seconds, code=proc.returncode,
                    stdout=digest(out), stderr=sha(proc.stderr or b""))

    with ThreadPoolExecutor(max_workers=workers) as pool:
        rows = list(pool.map(one, batch.values()))
    files = inventory_of(dest)
    require(files.keys() == batch.keys(), "wrong set of results")
    journal = BASE / ("steps-" + label + ".json")
    put(journal, encoded(rows) + b"\n")
    require(journal.name not in files, "path collision")
    pack(label, {journal.name: journal, **files})


class Results:
    """Read each result once by reconstructing its command from the master plan."""

    def __init__(self, bins, *, quiet_stderr=False):
        self.remaining = plan(t for v in bins.values() for t in v)
        self.locations = {}
        self.index = {}
        self.journals = {}
        for label, group in bins.items():
            dest = BASE / "returned" / label
            name = "steps-" + label + ".json"
            unpack(label, dest, expected=[name, *plan(group)])
            journal = dest / name
            self.journals[name] = journal
            rows = parse(journal.read_bytes())
            require(len(rows) == len(group), "wrong number of commands")
            for t, row in zip(group, rows, strict=True):
                p = dest / t.name
                stamp = dict(row)
                seconds = stamp.pop("seconds")
                err = stamp.pop("stderr")
                require(math.isfinite(seconds) and seconds >= 0 and
                        (not quiet_stderr or err == sha(b"")), t.name)
                require(stamp == dict(t.signature(), code=0, stdout=digest(p)), "mismatch " + t.name)
                self.locations[t.name] = p
                self.index[t.name] = row
        print("Matched commands and output hashes for", len(self.index), "successful steps")

    def take(self, task, dst=None):
        require(self.remaining.pop(task.name, None) == task, "unplanned or repeated call " + task.name)
        data = self.locations[task.name].read_bytes()
        item = self.index[task.name]
        require(sha(data) == item["stdout"] and item["code"] == 0, "output or exit changed")
        if dst is not None:
            put(dst, data)
        return data, item["code"]

    def complete(self):
        require(not self.remaining, "unconsumed commands " + str(list(self.remaining)[:5]))
        print("PASS every assigned command consumed exactly once,", len(self.index))
        return self.journals
