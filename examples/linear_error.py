"""Rebuild the 67-module linear-error proof directly from a v3.7.2 checkout.

No endpoint archives, precompiled project objects or middle-range claims are used.
Run inside buildkits/Lean/endpoint-review-v2 with Python 3.11 or later.
"""
from __future__ import annotations

import argparse
import os
from pathlib import Path
import runpy
import subprocess as sp
import sys

HERE = Path(__file__).resolve().parent
lib = runpy.run_path(str(HERE / 'lean_from_source.py'))
require, src, sha = (lib[k] for k in ['require', 'src', 'sha'])
NAME = 'Erdos272.erdos_272.variants.szabo_strong'


def closure():
    inv = Path('SHA256SUMS')
    require(sha(inv) == lib['INVENTORY'], 'Incorrect release inventory')
    rows = [s.split('  ') for s in inv.read_text().splitlines()]
    files = {n: h for h, n in rows}
    require(len(files) == len(rows) == 9288, 'Incomplete inventory')
    seen = set()

    def check(name):
        p = Path(name)
        require(p.is_file() and not p.is_symlink() and sha(p) == files[name], name)
        seen.add(name)

    for p in ['MODULES', 'lakefile.toml', 'lean-toolchain', 'lake-manifest.json',
              'correspondence.py', 'source-272.lean.txt', 'OuterBridge.lean']:
        check(p)
    names = set(Path('MODULES').read_text().splitlines() + lib['EXTRA'])
    deps, imports, pending = {}, set(), ['Strong']
    while pending:
        m = pending.pop()
        if m in deps:
            continue
        require(m in names and lib['FQ'].fullmatch(m), 'Unknown module ' + m)
        check(str(src(m)))
        reqs = {x.decode('ascii') for x in lib['IMPORT'].findall(src(m).read_bytes())}
        deps[m] = reqs & names
        pending.extend(deps[m])
        imports.update(reqs - names)
    require(len(deps) == 67 and 'OuterBridge' not in deps, 'Unexpected proof graph')
    require(imports and all(m.startswith(('Mathlib.', 'Lean.', 'Init.')) for m in imports),
            'Unexpected external module')
    print('Checked', len(seen), 'source and configuration hashes against', lib['INVENTORY'])
    return deps, files, sorted(m for m in imports if m.startswith('Mathlib.'))


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--imports', type=Path, help='write external cache targets, then stop')
    ap.add_argument('--packages', type=Path, default=Path('.lake/packages'))
    ap.add_argument('--out', type=Path, help='new build directory')
    ap.add_argument('--jobs', type=int, default=3)
    ns = ap.parse_args()
    deps, files, externals = closure()
    sp.run([sys.executable, '-ISB', 'correspondence.py'], check=True)
    if ns.imports:
        with ns.imports.open('x') as f:
            print(*externals, sep='\n', file=f)
        return
    require(ns.out and ns.jobs > 0, 'Specify --out and a positive processor count')
    version = sp.check_output(['lean', '--version'], text=True).strip()
    require(lib['LEAN_COMMIT'] in version and '4.36.0' in version, 'Compiler mismatch')
    print(version)
    out = ns.out.resolve()
    out.mkdir(parents=True, exist_ok=False)
    obj = out / 'obj'
    obj.mkdir()
    paths = lib['packages'](ns.packages.resolve())
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(obj)] + paths), LEAN_NUM_THREADS='1')
    compiler = ['lean', '-j1', '-DautoImplicit=false', '-DwarningAsError=true']
    lib['build'](deps, obj, env, compiler, ns.jobs, 0, files)
    print('Built all 67 modules. Build record SHA256', sha(out / 'built.tsv'))
    print((out / 'built.tsv').read_text(), end='')
    printer = HERE / 'PrintStrong.lean'
    print(printer.read_text(), end='')
    r = sp.run([*compiler, str(printer)], env=env, text=True, stdout=sp.PIPE, stderr=sp.STDOUT)
    print(r.stdout, end='', flush=True)
    r.check_returncode()
    expected = f"'{NAME}' depends on axioms: [propext, Classical.choice, Quot.sound]"
    require([s for s in r.stdout.splitlines() if 'depends on axioms:' in s] == [expected],
            'Unexpected axiom output')
    require(closure() == (deps, files, externals), 'Sources changed during build')
    print('Replaying Strong and its imports into an empty Lean environment.', flush=True)
    sp.run(['leanchecker', '--fresh', '--verbose', 'Strong'], env=env, check=True)
    print('PASS linear-error theorem with fresh kernel replay. Exact values for all N remain separate.')


if __name__ == '__main__':
    main()
