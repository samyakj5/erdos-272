"""Disjoint source build of the Erdős 272 endpoint theorems for public CI.

Run in the endpoint source directory. See docs/endpoint-ci.md. The published
source inventory determines the files and the import graph determines the cut.
Only the pinned external packages may use a preexisting dependency cache.
"""
from __future__ import annotations

import argparse
from collections import Counter, defaultdict
from concurrent import futures
import heapq
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess as sp
import sys
import zipfile
import time

HERE = Path(__file__).resolve().parent
release = runpy.run_path(str(HERE / 'lean_from_source.py'))
src, sha, require = (release[k] for k in ('src', 'sha', 'require'))
COMPILER = ['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true']
ALL = ('.olean', '.olean.server', '.olean.private', '.ir.sig', '.ir')
PUBLIC = ('.olean',)


def closure(deps, starts):
    seen, stack = set(), list(starts)
    while stack:
        m = stack.pop()
        if m not in seen:
            seen.add(m)
            stack.extend(deps[m])
    return seen


def split(deps):
    # Each remaining vertex has at most one user after removing the shared closure.
    users = Counter(m for row in deps.values() for m in row)
    core = closure(deps, [m for m, n in users.items() if n > 1])
    residual = {m: ds - core for m, ds in deps.items() if m not in core}
    join = {m for m in residual if not m.startswith('Conjectures.Erdos272.') or
            len(closure(residual, [m])) > 8}
    roots = sorted(set().union(*(deps[m] for m in join)) - (core | join))
    # These names identify slots in the existing workflow. Spread each
    # of the three ranges over all twenty slots to avoid concentrating
    # the large certificates for N = 20 on just two runners.
    slots = [p + str(i) for p, k in [('upper', 12), ('small', 6), ('twenty', 2)]
             for i in range(k)]
    parts = {slot: set() for slot in slots}
    for name in ('ThreeHundred', 'FiniteNineteen', 'Twenty'):
        band = closure(deps, ['Conjectures.Erdos272.' + name])
        branches = [m for m in roots if m in band]
        for i, slot in enumerate(slots):
            parts[slot].update(closure(residual, branches[i::len(slots)]))
    assigned = {**parts, 'core': core, 'join': join}
    require(all(assigned.values()) and Counter(m for group in assigned.values() for m in group)
            == Counter(deps.keys()), 'Incomplete or overlapping membership')
    for name, part in assigned.items():
        free = set() if name == 'core' else (set(deps) if name == 'join' else core)
        require(all(deps[m] <= (part | free) for m in part), 'Invalid cut at ' + name)
    return assigned


def name_of(m, ext):
    return m.replace('.', '/') + ext


def external_imports(deps):
    imports = {imp.decode('ascii') for m in [*deps, 'Audit']
               for imp in release['IMPORT'].findall(src(m).read_bytes())}
    external = imports - set(deps)
    require(all(n.startswith(('Mathlib.', 'Lean.', 'Init.')) for n in external),
            f'Unknown import {external}')
    return sorted(n for n in external if n.startswith('Mathlib.'))


def setup(out, name, public):
    # Resolve previously checked Lean interfaces in the same way as a Lake
    # module build. Leave the import list to the source header. The job
    # never changes theorem declarations, skips proofs or loads a plugin.
    path = out / (name + '.setup.json')
    arts = {m: [[str(out / 'obj' / name_of(m, '.olean'))], []] for m in sorted(public)}
    info = dict(name=name, isModule=True, importArts=arts, dynlibs=[], plugins=[], options={})
    path.write_text(json.dumps(info, separators=(',', ':')))
    return ['--setup=' + str(path)]


def compile_part(name, out, env, deps, groups, files, workers):
    part, obj = groups[name], out / 'obj'
    imported = set(deps) - groups['core'] - part if name == 'join' else set()
    children = defaultdict(set)
    remaining = {}
    for m in part:
        local = deps[m] & part
        remaining[m] = len(local)
        for dep in local:
            children[dep].add(m)
    ready, pending, done = [], {}, set()
    # The N = 20 certificates can have high peak memory use. Give each
    # the entire runner. The shared inputs have their own build step.
    solo = set() if name == 'core' else part & closure(deps, ['Conjectures.Erdos272.Twenty'])

    def enqueue(m):
        heapq.heappush(ready, (m not in solo, -len(children[m]), -src(m).stat().st_size, m))

    def compile_one(m):
        target = obj / name_of(m, '.olean')
        target.parent.mkdir(exist_ok=True, parents=True)
        require(not target.exists(), 'Old output at ' + m)
        options = setup(out, m, imported & closure(deps, deps[m])) if imported else []
        t = time.monotonic()
        p = sp.run([*COMPILER, *options, '-o', str(target), str(src(m))],
                   stdout=sp.PIPE, stderr=sp.STDOUT, text=True, errors='replace', env=env)
        if p.returncode or not target.is_file():
            raise RuntimeError(f'{m} failed ({p.returncode})\n{p.stdout[-6000:]}')
        duration = time.monotonic() - t
        if options:
            (out / (m + '.setup.json')).unlink()
        row = (m, files[str(src(m))], sha(target), f'{duration:.3f}')
        # These files were generated in this job. A leaf with no further users
        # on this runner needs only its exported interface for the final job.
        if name not in ('core', 'join') and not children[m]:
            for ext in ALL[1:]:
                (obj / name_of(m, ext)).unlink(missing_ok=True)
        return row

    for m, count in remaining.items():
        if count == 0:
            enqueue(m)
    with (out / (name + '.tsv')).open('x') as log, futures.ThreadPoolExecutor(workers) as pool:
        while ready or pending:
            while ready and len(pending) < workers:
                if pending and (ready[0][-1] in solo or any(m in solo for m in pending.values())):
                    break
                m = heapq.heappop(ready)[-1]
                pending[pool.submit(compile_one, m)] = m
            require(pending, 'Unsatisfied imports')
            for future in futures.wait(pending, return_when=futures.FIRST_COMPLETED).done:
                m = pending.pop(future)
                row = future.result()
                require(m == row[0] and m not in done, m)
                print(*row, sep='\t', file=log, flush=True)
                done.add(m)
                if len(done) <= 3 or len(done) % 25 == 0 or len(done) == len(part):
                    print(name, len(done), '/', len(part), m, row[-1], 'seconds', flush=True)
                for child in children[m]:
                    remaining[child] -= 1
                    if not remaining[child]:
                        enqueue(child)
    require(done == part, 'Incomplete or cyclic build')
    return done


def inspect(out, env, groups):
    public = set().union(*(v for k, v in groups.items() if k not in ('join', 'core')))

    def check(name, filename):
        args = [*COMPILER, *setup(out, name, public), str(filename)]
        r = sp.run(args, stdout=sp.PIPE, stderr=sp.STDOUT, text=True, env=env)
        print(r.stdout, end='', flush=True)
        r.check_returncode()
        (out / (name + '.txt')).write_text(r.stdout)
        return r.stdout

    audit = check('Audit', 'Audit.lean')
    targets = re.findall(r'(?m)^#audit_endpoint (\S+)$', Path('Audit.lean').read_text())
    require(len(targets) == len(set(targets)) == 16 and
            all(t + ' passed the axiom audit.' in audit for t in targets), 'Audit mismatch')
    printer = HERE / 'PrintEndpoints.lean'
    require(sha(printer) == release['PRINTER'], 'Unexpected printer source')
    print(printer.read_text(), end='')
    text = check('PrintEndpoints', printer)
    expected = {f"'{n}' depends on axioms: [propext, Classical.choice, Quot.sound]"
                for n in release['TARGETS']}
    require(Counter(s for s in text.splitlines() if 'depends on axioms:' in s)
            == Counter(expected), 'Axiom lists differ')


def ticket():
    rev, run = (os.environ[k] for k in ('GITHUB_SHA', 'GITHUB_RUN_ID'))
    require(re.fullmatch('[a-f0-9]{40}', rev) and run.isdigit(), 'Invalid build identity')
    return [rev, run, release['INVENTORY']]


def members(group, name):
    return sorted(name_of(m, e) for m in group for e in (ALL if name == 'core' else PUBLIC))


def verify_record(text, part, files, obj):
    rows = [s.split('\t') for s in text.splitlines()]
    require(len(rows) == len(part) and {r[0] for r in rows} == part, 'Module set mismatch')
    for m, source, public, elapsed in rows:
        require(files[str(src(m))] == source and float(elapsed) >= 0, 'Source mismatch ' + m)
        require(sha(obj / name_of(m, '.olean')) == public, 'Interface mismatch ' + m)
    return {r[0]: '\t'.join(r) for r in rows}


def pack(out, name, groups, files):
    obj = out / 'obj'
    part = groups[name]
    rows = (out / (name + '.tsv')).read_text()
    verify_record(rows, part, files, obj)
    paths = members(part, name)
    sums = {p: sha(obj / p) for p in paths}
    meta = dict(build=ticket(), group=name, rows=rows, objects=sums)
    target = out / (name + '.zip')
    with zipfile.ZipFile(target, 'x', compression=zipfile.ZIP_DEFLATED, compresslevel=2) as arc:
        arc.writestr('record.json', json.dumps(meta, sort_keys=True))
        for rel in paths:
            arc.write(obj / rel, rel)
    print('Packed', name, len(paths), 'outputs', target.stat().st_size, 'bytes', sha(target))


def restore(archive, name, groups, files, out):
    obj = out / 'obj'
    part = groups[name]
    paths = members(part, name)
    with zipfile.ZipFile(archive) as arc:
        require(arc.namelist() == ['record.json', *paths], 'Incorrect artifact members ' + name)
        meta = json.loads(arc.read('record.json'))
        require(meta['build'] == ticket() and meta['group'] == name,
                'Wrong source commit, run, inventory or group')
        require(set(meta['objects']) == set(paths), 'Incorrect digest inventory')
        for rel in paths:
            dest = obj / rel
            dest.parent.mkdir(exist_ok=True, parents=True)
            with arc.open(rel) as source, dest.open('xb') as target:
                shutil.copyfileobj(source, target, 1024 * 1024)
            require(sha(dest) == meta['objects'][rel], 'Digest mismatch at ' + rel)
    print('Checked', name, len(part), 'modules', sha(archive))
    return verify_record(meta['rows'], part, files, obj)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('group')
    parser.add_argument('--inputs', type=Path, help='archives downloaded from this run')
    parser.add_argument('--out', type=Path, required=True, help='new output directory')
    parser.add_argument('--jobs', type=int, default=3)
    parser.add_argument('--imports', type=Path, help='write Mathlib module list first')
    args = parser.parse_args()
    out, name = args.out.resolve(), args.group
    print('Build', ticket(), name)
    files = release['read_inventory']()
    deps = release['plan'](files)
    groups = split(deps)
    print('Disjoint module counts', {k: len(v) for k, v in groups.items()})
    require(name in groups and args.jobs > 0, 'Bad group or concurrency')
    require(len(groups) == 22 and len(groups['core']) == 1287 and len(groups['join']) == 126,
            'Changed release graph')
    sp.run([sys.executable, '-ISB', 'correspondence.py'], check=True)
    if args.imports:
        with args.imports.open('x') as f:
            print(*external_imports(deps), sep='\n', file=f)
        return
    version = sp.check_output(['lean', '--version'], text=True).strip()
    require(release['LEAN_COMMIT'] in version and '4.36.0' in version, 'Wrong compiler')
    print(version, 'driver', sha(Path(__file__)))
    paths = release['packages'](Path('.lake/packages').resolve())
    out.mkdir(exist_ok=False, parents=True)
    obj = out / 'obj'
    obj.mkdir()
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj)] + paths), LEAN_NUM_THREADS='1')
    records = {}
    needed = set(groups) - {'join'} if name == 'join' else ({'core'} if name != 'core' else set())
    if needed:
        require(args.inputs and {p.name for p in args.inputs.iterdir()} == {q + '.zip' for q in needed},
                'Missing or extra input group')
        for q in sorted(needed):
            records.update(restore(args.inputs / (q + '.zip'), q, groups, files, out))
    print('Compiling', len(groups[name]), 'fresh modules with', args.jobs, 'workers')
    done = compile_part(name, out, env, deps, groups, files, args.jobs)
    require(set(records).isdisjoint(done), 'Reused project module')
    require({str(p.relative_to(obj)) for p in obj.rglob('*.olean')} ==
            {name_of(m, '.olean') for m in set(records) | done}, 'Unexpected object set')
    require(all(sha(src(m)) == files[str(src(m))] for m in done), 'Source changed')
    if name != 'join':
        pack(out, name, groups, files)
        return
    records.update(verify_record((out / 'join.tsv').read_text(), done, files, obj))
    require(set(records) == set(deps) and len(records) == 9277, 'Missing module')
    with (out / 'modules.tsv').open('x') as f:
        for m in sorted(records):
            print(records[m], file=f)
    print('All 9,277 module records match the source and exported interfaces.',
          sha(out / 'modules.tsv'))
    inspect(out, env, groups)
    require(release['read_inventory']() == files, 'Changed inputs')
    print('PASS 9277 source modules, 16 audit targets and 4 printed axiom lists.')
    print('The fresh kernel replay and the mathematical argument for 21 through 299 are separate.')


if __name__ == '__main__':
    main()
