"""Build the v3.7.2 endpoint modules from Lean source and print their axioms.

Run in the extracted endpoint-review-v2 directory. Needs Lean 4.36.0,
Python 3.11+, git, and the pinned external libraries already built.
This does not run the additional leanchecker --fresh audit.
"""
from __future__ import annotations

import argparse
import concurrent.futures as futures
import hashlib
import heapq
import json
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import time
from collections import defaultdict

INVENTORY = '71c8eaf7e5395e1a141221c20088523925f93504992b2cf960ed5959933d13da'
PRINTER = 'f9a2ebb6eacd4c41789cc975d55815951712182d323b0a53b415f460babe8eec'
LEAN_COMMIT = '611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9'
EXTRA = [
    'Conjectures.Erdos272.Outer', 'Conjectures',
    'FormalConjecturesForMathlib.Combinatorics.AP.Basic',
    'Definitions', 'Bridge', 'Tail', 'Strong', 'OuterBridge',
]
TARGETS = [
    'Conjectures.Erdos272.erdos_272_outer_20_300',
    'Erdos272.outer_value_20_300',
    'Erdos272.erdos_272.variants.szabo_strong',
    'Erdos272.remaining_values_21_299',
]
IMPORT = re.compile(rb'(?m)^[ \t]*(?:(?:public|private|meta|all)[ \t]+)*import[ \t]+(?:all[ \t]+)?([A-Za-z0-9_.]+)')
FQ = re.compile(r'^[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)*$')


def require(ok, what):
    if not ok:
        raise RuntimeError(what)


def sha(path):
    with path.open('rb') as fp:
        return hashlib.file_digest(fp, 'sha256').hexdigest()


def src(module):
    return Path(module.replace('.', '/') + '.lean')


def read_inventory():
    inv = Path('SHA256SUMS')
    require(sha(inv) == INVENTORY, 'Wrong source inventory')
    rows = [s.split('  ') for s in inv.read_text().splitlines()]
    files = {n: h for h, n in rows}
    require(len(files) == len(rows) == 9288, 'Incomplete inventory')
    for name, h in files.items():
        p = Path(name)
        require(p.is_file() and not p.is_symlink() and sha(p) == h, 'Digest mismatch for ' + name)
    require(not any(Path('Conjectures').rglob('*.olean')), 'Remove project objects from the source tree')
    return files


def plan(files):
    names = Path('MODULES').read_text().splitlines() + EXTRA
    require(len(set(names)) == len(names) == 9277, 'Wrong module count')
    require({str(src(m)) for m in names} | {'Audit.lean'} ==
            {k for k in files if k.endswith('.lean')}, 'Unaccounted source')
    universe = set(names)
    deps = {}
    for m in names:
        require(FQ.fullmatch(m), 'Invalid module name')
        imps = {x.decode('ascii') for x in IMPORT.findall(src(m).read_bytes())}
        local = imps & universe
        require(all(d in local for d in imps if d.startswith('Conjectures.')), 'Unknown import in ' + m)
        deps[m] = local
    # Require that every local module is reachable from the checked theorem.
    closure = set()
    stack = ['OuterBridge']
    while stack:
        m = stack.pop()
        if m not in closure:
            closure.add(m)
            stack.extend(deps[m])
    require(closure == universe, 'Missing dependencies ' + str(sorted(universe - closure)[:8]))
    return deps


def packages(root):
    versions = json.loads(Path('lake-manifest.json').read_bytes())['packages']
    require(len({item['name'] for item in versions}) == len(versions) == 9, 'Bad package list')
    paths = []
    for item in versions:
        p = root / item['name']
        git = ['git', '-C', str(p)]
        rev = sp.check_output(git + ['rev-parse', 'HEAD'], text=True).strip()
        require(rev == item['rev'], 'Unpinned ' + item['name'])
        require(not sp.check_output(git + ['status', '--porcelain', '--untracked-files=normal']),
                'Changed dependency ' + item['name'])
        lib = p / '.lake/build/lib/lean'
        # A pinned package with no imports here may have no library directory.
        if lib.is_dir():
            require(not (lib / 'Conjectures').exists(), 'Project object in dependency')
            paths.append(str(lib.resolve()))
        print('PACKAGE', item['name'], rev)
    require(paths, 'No dependency objects')
    return paths


def room(min_gib):
    if min_gib == 0:
        return True
    stat = Path('/proc/meminfo').read_text()
    m = re.search(r'(?m)^MemAvailable:\s+(\d+)\s+kB', stat)
    return int(m[1]) >= min_gib * 1024 * 1024


def build(deps, out, env, compiler, workers, reserve, files):
    def compile_one(m):
        inp = src(m)
        target = out / inp.with_suffix('.olean')
        target.parent.mkdir(exist_ok=True, parents=True)
        require(not target.exists(), 'Existing object for ' + m)
        before = time.monotonic()
        r = sp.run([*compiler, '-o', str(target), str(inp)], env=env,
                   stdout=sp.PIPE, stderr=sp.STDOUT, text=True, errors='replace')
        if r.returncode or not target.is_file():
            raise RuntimeError(f'{m} failed with status {r.returncode}\n{r.stdout[-5000:]}')
        return (m, files[str(inp)], sha(target), f'{time.monotonic()-before:.3f}')

    children = defaultdict(set)
    remain = {m: len(reqs) for m, reqs in deps.items()}
    for m, reqs in deps.items():
        for d in reqs:
            children[d].add(m)
    ready, pending = [], {}
    def push(m):
        heapq.heappush(ready, (-len(children[m]), -src(m).stat().st_size, m))
    for m in remain:
        if not remain[m]:
            push(m)
    count = 0
    with (out.parent / 'built.tsv').open('x') as log, futures.ThreadPoolExecutor(workers) as pool:
        while ready or pending:
            while ready and len(pending) < workers and room(reserve):
                m = heapq.heappop(ready)[2]
                pending[pool.submit(compile_one, m)] = m
            if not pending:
                time.sleep(10)
                continue
            done, _ = futures.wait(pending, return_when=futures.FIRST_COMPLETED)
            for future in done:
                m = pending.pop(future)
                row = future.result()
                require(row[0] == m, 'Unexpected result')
                print(*row, sep='\t', file=log, flush=True)
                count += 1
                if count <= 5 or count % 100 == 0 or m.endswith(('RollTwenty', 'StampTwenty', 'VeilTwenty', 'OuterBridge')):
                    print('BUILT', count, 'of', len(deps), m, row[-1], 's', flush=True)
                for child in children[m]:
                    remain[child] -= 1
                    if remain[child] == 0:
                        push(child)
    require(count == len(deps) and not any(remain.values()), 'Incomplete or cyclic import graph')
    require({str(p.relative_to(out)) for p in out.rglob('*.olean')} ==
            {str(src(m).with_suffix('.olean')) for m in deps}, 'Object set mismatch')


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--packages', type=Path, default=Path('.lake/packages'))
    ap.add_argument('--out', type=Path, required=True, help='new, empty output directory')
    ap.add_argument('--jobs', type=int, default=2)
    ap.add_argument('--reserve-gib', type=int, default=0, help='Linux only, pause launches below this much free memory')
    ap.add_argument('--plan-only', action='store_true')
    args = ap.parse_args()
    require(args.jobs > 0 and args.reserve_gib >= 0, 'Invalid limits')
    printer = Path(__file__).resolve().with_name('PrintEndpoints.lean')
    require(sha(printer) == PRINTER, 'Printer mismatch')
    start = time.monotonic()
    print('SOURCE', INVENTORY, 'DRIVER', sha(Path(__file__)), 'PRINTER', PRINTER)
    files = read_inventory()
    deps = plan(files)
    print('Inventory and import graph cover', len(deps), 'project modules.')
    if args.plan_only:
        return
    sp.run([sys.executable, '-ISB', 'correspondence.py'], check=True)
    version = sp.check_output(['lean', '--version'], text=True).strip()
    require(LEAN_COMMIT in version and '4.36.0' in version, 'Compiler version mismatch')
    print(version)
    libs = packages(args.packages.resolve())
    out = args.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    obj = out / 'obj'
    obj.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj)] + libs), LEAN_NUM_THREADS='1')
    compiler = ['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true']
    build(deps, obj, env, compiler, args.jobs, args.reserve_gib, files)
    def inspect(p):
        s = sp.check_output([*compiler, str(p)], env=env, text=True)
        print(s, end='', flush=True)
        return s

    audit = inspect('Audit.lean')
    targets = re.findall(r'(?m)^#audit_endpoint (\S+)$', Path('Audit.lean').read_text())
    require(len(targets) == len(set(targets)) == 16 and all(
        t + ' passed the axiom audit.' in audit for t in targets), 'Missing audit output')
    dest = out / 'PrintEndpoints.lean'
    shutil.copyfile(printer, dest)
    require(sha(dest) == PRINTER, 'Copied input mismatch')
    # No object is emitted for the two inspections.
    text = inspect(dest)
    expected = {f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]" for n in TARGETS}
    require({l for l in text.splitlines() if 'depends on axioms:' in l} == expected,
            'Unexpected axiom output')
    (out / 'axioms.txt').write_text(text)
    require(read_inventory() == files, 'Changed source')
    print('MODULE LOG SHA256', sha(out / 'built.tsv'))
    print('PASS from source. 9277 modules, 16 audit targets, 4 printed axiom lists.')
    print('This run does not include leanchecker --fresh or prove the middle range.')
    print('Elapsed seconds', round(time.monotonic() - start, 1))


if __name__ == '__main__':
    main()
