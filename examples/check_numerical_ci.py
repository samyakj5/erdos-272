"""Check the public numerical runs and read saved outputs without extraction.

This check never executes any archived program. It checks coverage of the
recorded workflow jobs and integrity of reports. For a fresh calculation use
REPLAY.md or dispatch the numerical workflows on their specified revisions.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

PINS = {
    "four": (50498846263, "47446fc104372fdaa0fec9201be85a2e4fbc02d2"),
    "geometry": (50499092597, "ae88471100bec4c7f5d07c5633604ed1ebd21635"),
    "pivots": (50499397732, "380bfb0a40bd07cf3240711797f257ba455a3d56"),
    "appendix": (50499576950, "97da17856bad02ea2e354fac8cf2fb5837e28399"),
    "five": (50499770616, "5733d4fe27ac2daf68e3390991ed7d7d5e876f46"),
}
PUBLISHED = ("five", "pivots", "geometry", "appendix", "four",)
BUILD = "772c528c81bfaeb614525fd5827a38850edb3c429d49313f626430b34a03811f"
WEB = "https://github.com/samyakj5/erdos-272/actions/runs/"
FOLDER = Path(__file__).resolve().parents[1] / "docs/ci-numerical"
END = {
    "four": ["PASS 9813 START and DONE pairs, 48 disjoint shards, guard checked separately",
             "PASS 7295 guarded placements agree individually, 10021208 nodes"],
    "geometry": ["PASS core 499 invocations covering 1917 choices and 5869948 boxes",
                 "PASS nine 296 invocations covering 531 choices and 587866 boxes",
                 "PASS upper geometry 256 groups, 8994 primary codes, 13260783 boxes"],
    "pivots": ["CHECKED union 710 nominal inputs, 705 ordinary plus 6 supplements minus 1 overlap"],
    "appendix": ["Checked 684 fresh output files with 11071785 boxes.",
                 "Matched all 660 comparisons including the margin calculation.",
                 "PASS 660/660 schedule and support checks, full replay receipts matched."],
    "five": ["PASS Portico, Penthouse, weighted triples and size-five ledger"],
}


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def numbered(prefix, count):
    return [f"{prefix}-{i:02}" for i in range(count)]


def labels(name):
    return {
        "four": ["native", "common", "spark", *numbered("part", 48)],
        "geometry": ["tools", "small", "prices", "mixed", "selected",
                     *numbered("middle", 6), *numbered("upper", 8)],
        "pivots": [*numbered("lower", 4), *numbered("ordinary", 7), *numbered("extra", 3)],
        "appendix": ["support", *numbered("range", 12)],
        "five": ["endpoints", "triples", *numbered("base", 6), *numbered("article", 6)]
    }[name]


def load(raw):
    def unique(pairs):
        require(len(pairs) == len(dict(pairs)), "Duplicate key")
        return dict(pairs)
    return json.loads(raw, object_pairs_hook=unique)


def archive_shape(z):
    names = z.namelist()
    require(len(names) == len(set(names)) and
            sum(i.file_size for i in z.infolist()) < 2**30, "Repeated or oversized ZIP entries")
    for entry in z.infolist():
        n = entry.filename
        require(n and str(PurePosixPath(n)) == n and not n.startswith("/") and
                "\\" not in n and ".." not in PurePosixPath(n).parts and
                not stat.S_ISLNK(entry.external_attr >> 16) and not entry.is_dir(),
                "Unexpected archive path")
    return set(names)


def verify_zip(path, record, ref):
    """Check GitHub's archive digest and all members of the nested run packet."""
    a = record["artifact"]
    require(path.stat().st_size == a["bytes"] < 2**29, path.name)
    verify_bytes(path.read_bytes(), record, ref)
    print("Checked", path.name, a["files"], "members")


def verify_bytes(data, record, ref):
    a = record["artifact"]
    require(len(data) == a["bytes"] < 2**29 and sha(data) == a["sha256"], "GitHub digest mismatch")
    label = record["label"]
    with zipfile.ZipFile(io.BytesIO(data)) as z:
        require(archive_shape(z) == {label + ".zip"}, "Wrong outer members")
        raw = z.read(label + ".zip")
    require(sha(raw) == a["zip_sha256"], "Receipt digest mismatch")
    with zipfile.ZipFile(io.BytesIO(raw)) as z:
        names = archive_shape(z)
        r = load(z.read("receipt.json"))
        files = r.pop("files")
        require(r == dict(run=str(ref["id"]), revision=ref["head"], label=label, buildkits=BUILD),
                "Wrong proof inputs or run")
        require("receipt.json" not in files and names == set(files) | {"receipt.json"} and
                len(files) == a["files"] > 0, "Wrong membership")
        canonical = (json.dumps(files, indent=2, sort_keys=True) + "\n").encode()
        require(sha(canonical) == a["manifest_sha256"], "Wrong member inventory")
        for name, (digest, size) in files.items():
            content = z.read(name)
            require(len(content) == size and sha(content) == digest, name)
    return raw


def verify(key, record, folder=None):
    want = labels(key)
    rid, head = PINS[key]
    ref, jobs = record["run"], record["jobs"]
    require((ref["id"], ref["head"]) == (rid, head) and ref["url"] == WEB + str(rid)
            and ref["conclusion"] == "success" and ref["event"] == "workflow_dispatch",
            "Wrong revision, status or run")
    require(record["buildkits_sha256"] == BUILD, "Source inventory")
    report = key + "-report"
    require(Counter(j["label"] for j in jobs) == Counter([*want, report]), "Shard schedule")
    require(len({j["id"] for j in jobs}) == len({j["artifact"]["id"] for j in jobs}) == len(jobs),
            "Repeated job or artifact")
    consumed = {}
    for j in jobs:
        name, a = j["label"], j["artifact"]
        require(j["conclusion"] == "success" and j["started"] <= j["finished"] and
                j["url"] == ref["url"] + "/job/" + str(j["id"]), "Job status")
        expected = "audit-" + key if name == report else key + "-" + name
        require(a["name"] == expected and a["files"] > 0 and a["bytes"] > 0, "Artifact name")
        for h in ("sha256", "zip_sha256", "manifest_sha256"):
            require(re.fullmatch("[0-9a-f]{64}", a[h]), h)
        if name != report:
            consumed[name] = (a["files"], a["zip_sha256"])
        else:
            start = j["started"]
            terminal = a
        if folder is not None:
            path = folder / (expected + ".zip")
            if name == report or path.exists():
                verify_zip(path, j, ref)
    require(all(j["finished"] <= start for j in jobs if j["label"] != report),
            "Premature audit")
    output = record["audit_lines"]
    require(all(w in output for w in END[key]) and
            f"{report} {terminal['files']} files, ZIP SHA256 {terminal['zip_sha256']}" in output,
            "Missing final checks")
    checked = [re.fullmatch(r"Checked ([a-z0-9-]+) (\d+) files, ZIP SHA256 ([0-9a-f]{64})", s)
               for s in output]
    joined = [(m[1], (int(m[2]), m[3])) for m in checked if m]
    require(len(joined) == len(consumed) and dict(joined) == consumed, "Audit input mismatch")
    return len(want)


def verify_bundle(path, record):
    """The two compiler jobs transfer binaries. We retain only their digests."""
    rows = {j["artifact"]["name"] + ".zip": j for j in record["jobs"]
            if j["label"] not in ("tools", "native")}
    require(path.is_file() and not path.is_symlink() and path.stat().st_size < 2**28,
            "Missing or oversized result bundle")
    with zipfile.ZipFile(path) as bundle:
        require(archive_shape(bundle) == set(rows), "Wrong saved job set")
        for name, j in rows.items():
            item = bundle.getinfo(name)
            require(item.file_size == j["artifact"]["bytes"] < 2**28, name)
            verify_bytes(bundle.read(item), j, record["run"])
    return len(rows)


def read_member(path, record, request):
    label, sep, member = request.partition("/")
    rows = {j["label"]: j for j in record["jobs"] if j["label"] not in ("tools", "native")}
    require(label in rows, "Choose a saved job label from " + ", ".join(sorted(rows)))
    j = rows[label]
    with zipfile.ZipFile(path) as z:
        raw = verify_bytes(z.read(j["artifact"]["name"] + ".zip"), j, record["run"])
    with zipfile.ZipFile(io.BytesIO(raw)) as packet:
        if not sep:
            for n in sorted(packet.namelist()):
                print(n)
            return
        require(member in packet.namelist(), "Unknown file in " + label)
        content = packet.read(member).decode("utf-8")
        require(all(c in "\n\t\r" or (ord(c) >= 32 and not 127 <= ord(c) < 160)
                    for c in content), "Only plain text can be displayed")
        print(content, end="" if content.endswith("\n") else "\n")


def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("keys", nargs="*", help="Optional group names, default all saved groups")
    args.add_argument("--archives", type=Path, help="Check each selected audit-*.zip and any shard ZIPs present")
    args.add_argument("--show", metavar="LABEL[/FILE]",
                      help="For a single group, show the files in a job or the text of one file")
    ns = args.parse_args()
    keys = ns.keys or list(PUBLISHED)
    require(set(keys) <= set(PUBLISHED) and len(keys) == len(set(keys)),
            "Choose each saved group at most once from " + ", ".join(PUBLISHED))
    require(ns.show is None or len(keys) == 1, "--show needs exactly one group")
    count = saved = 0
    for key in keys:
        record = load((FOLDER / (key + ".json")).read_bytes())
        size = verify(key, record, ns.archives)
        path = FOLDER / (key + ".zip")
        saved += verify_bundle(path, record)
        if ns.show is not None:
            read_member(path, record, ns.show)
            return
        print(key, size, "inputs and final audit matched", record["run"]["url"])
        count += size
    print("Checked", count, "input records and", len(keys),
          "audit." if len(keys) == 1 else "audits.", saved, "text archives verified.")
    print("This checks the public evidence. It does not repeat the computations or prove the reductions.")


if __name__ == "__main__":
    main()
