"""Replay and join the early and late geometric schedules on 150..299."""
import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

if not (__debug__ and sys.flags.isolated and sys.dont_write_bytecode and
        sys.version_info >= (3, 11) and sys.maxsize >= 2**63-1):
    raise SystemExit('Use 64-bit CPython 3.11+ with python3 -IBu')
ROOT = Path(__file__).resolve().parent
QA, KIT, NATIVE = (ROOT / name for name in ('phase150QA', 'upper150', 'native150'))
BASE = Path('independent/assembled150')
NATIVE_GROUPS = {
    'L0903': (52, 'corridor', [150, 156, 158], 29989),
    'L2890': (25, 'walk', [151, 153, 154, 155, 157], 45326),
    'L2895': (210, 'walk', [152], 4438),
}
LOW = {f'L{i:04}' for i in range(0, 316, 35)}


def digest(p):
    assert p.is_file() and p.resolve() == p, p
    return sha256(p.read_bytes()).hexdigest()


def inventory(root, extra=()):
    names = set(extra)
    manifest = root/'SHA256SUMS'
    digest(manifest)
    for row in manifest.read_text().splitlines():
        value, name = row.split('  ', 1)
        path = root/name
        assert not Path(name).is_absolute() and '..' not in Path(name).parts
        assert name not in names and digest(path) == value, name
        names.add(name)
    assert names
    for path in root.rglob('*'):
        assert not path.is_symlink(), path
        if path.is_file() and path != manifest:
            assert path.relative_to(root).as_posix() in names, path


def inputs():
    inventory(QA)
    inventory(KIT)
    assert digest(QA/'prepare.py') == '9980a93c337a8c5952f4a2453e9a559a9568c3a514ea1026a6f242773fe96ab4'
    assert digest(QA/'schedule.py') == 'e9da36c8b44452ae03c23b8bed7b5b82198423170a77cf95096c3ff5f94c9eba'
    assert digest(QA/'weights.tsv') == 'cfb047b49f52305e5d6f9549ef16886774bb35ecbb4880d2d649b6020fcd21d5'
    assert digest(KIT/BASE/'review/band150/selected.log') == '0ac4a8409a7209bce5d68a306ff129ff0e4edbcf5c460b28df84c99638a0c822'
    sys.path.insert(0, str(QA))
    import schedule as q
    q.verify_inputs(KIT)
    todo, work, rows, recheck = q.jobs(KIT)
    bins = q.bins(todo, work, 'all', 266)
    assert all(len(part) == 1 for part in bins)
    plan = {part[0]: i for i, part in enumerate(bins)}
    assert len(plan) == 266 and len(rows) == 2896
    domain = {(n, k, h, j) for n in range(150, 258)
              for k in range(4 if n <= 188 else 5 if n <= 209 else 6, 12)
              for h in range(k, 12 + int(n >= 210)) for j in (1, 2, 3)
              if not (n <= 168 and k >= 8 and h == 11)
              and not (169 <= n <= 186 and k == h == 11)}
    seen, late, redundant = Counter(), Counter(), set()
    for key, (_, args) in todo.items():
        if not key.startswith('L'):
            assignments = q.required(args)
            assert any(k >= 7 for _, k, _, _ in assignments)
            late.update(assignments)
            continue
        selected = [rows[int(i)] for i in args[2:]]
        if all(row[3] <= 6 for row in selected):
            redundant.add(key)
        for _, a, b, k, h, v, j, count in selected:
            assert a <= b and h <= v and count >= 0
            seen.update((n, k, t, j) for n in range(a, b+1) for t in range(h, v+1))
        if key in NATIVE_GROUPS:
            index, method, boards, total = NATIVE_GROUPS[key]
            assert plan[key] == index and [row[1] for row in selected] == boards
            assert all(recheck.normalize(row[0])[0] == method and row[1] == row[2]
                       and row[3:7] == (10, 10, 10, 1) for row in selected)
            assert sum(row[-1] for row in selected) == total
    assert seen == Counter(domain) and len(domain) == 9414 + 168
    assert sum(k >= 7 for _, k, _, _ in domain) == 5298
    assert len(late) == 4216 and sum(k >= 7 for _, k, _, _ in late) == 3696
    assert redundant == LOW and NATIVE_GROUPS.keys() <= plan.keys()
    return q, todo, rows, recheck, plan


def native_pin(q):
    assert digest(KIT/'SHA256SUMS') == digest(NATIVE/'SHA256SUMS')
    q.verify_inputs(NATIVE)
    alg = NATIVE/BASE/'algebra'
    for src in (QA/'native').iterdir():
        if src.suffix in ('.cpp', '.py'):
            assert digest(src) == digest(alg/src.name)
    names = {'fast_side', 'libcheck_corr', 'libcheck_sharp', 'libreactor',
             'libatlas', 'libflank', 'libcontour'}
    manifest = alg/'NATIVE.sha256'
    inventory(NATIVE, [(BASE/'algebra'/x).as_posix() for x in
                       ['NATIVE.sha256', *(s+'.so' for s in names),
                        *(src.name for src in (QA/'native').iterdir())]])
    for line in manifest.read_text().splitlines():
        value, name = line.split('  ', 1)
        assert name in {x+'.so' for x in names} and digest(alg/name) == value
        names.remove(name[:-3])
    assert not names
    return digest(manifest)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('action', choices=('plan', 'run', 'check'))
    p.add_argument('--archive', action='store_true', help='include all ten low-only groups')
    p.add_argument('--out', type=Path)
    p.add_argument('--parts', type=int, default=1)
    p.add_argument('--part', type=int, default=0)
    opt = p.parse_args()
    if opt.action != 'plan' and sys.platform != 'linux':
        raise SystemExit('The numerical run and its check require 64-bit Linux')
    q, todo, rows, recheck, plan = inputs()
    keys = [k for k in plan if opt.archive or k not in LOW]
    assert len(keys) == (266 if opt.archive else 256)
    assert 0 <= opt.part < opt.parts <= len(keys)
    if opt.action == 'plan':
        for i, key in enumerate(keys):
            print(i % opt.parts, plan[key], key, 'fast' if key in NATIVE_GROUPS else 'python')
        print('Selected', len(keys), 'groups covering 5298 early and 3696 late primary codes')
        return
    if opt.out is None:
        p.error('Choose a result directory with --out')
    out = opt.out.resolve()
    assert not any(out.is_relative_to(d) for d in (QA, KIT, NATIVE))
    build = native_pin(q)
    if opt.action == 'run':
        for key in keys[opt.part::opt.parts]:
            fast = key in NATIVE_GROUPS
            subprocess.run([sys.executable, '-IBu', QA/'schedule.py', 'run',
                            NATIVE if fast else KIT, '--scope', 'all', '--workers', '266',
                            '--index', str(plan[key]), '--results', out, '--strict',
                            '--mode', 'fast' if fast else 'python'], check=True)
        return
    assert opt.parts == 1
    assert {f.name for f in out.iterdir()} == {k+s for k in keys for s in ('.log', '.json')}
    counts = Counter()
    pins = [digest(KIT/'SHA256SUMS'), digest(QA/'SHA256SUMS')]
    for key in keys:
        _, args = todo[key]
        fast = key in NATIVE_GROUPS
        argv = list(args) + (['--boost'] if fast else [])
        fp = pins + ['fast' if fast else 'python', 'all', 266] + ([build] if fast else [])
        log, receipt = out/(key+'.log'), out/(key+'.json')
        assert receipt.is_file() and not receipt.is_symlink()
        logpin = digest(log)
        total = q.validate(key, args, log.read_text().splitlines(), rows, recheck, strict=True)
        assert json.loads(receipt.read_text()) == [key, argv, fp, logpin, total], key
        if fast:
            assert total == NATIVE_GROUPS[key][-1]
        if key.startswith('L'):
            counts[150] += total
        else:
            bands = {next(a for a in (290, 284, 280, 270, 258) if a <= n)
                     for n, _, _, _ in q.required(args)}
            assert len(bands) == 1
            counts[bands.pop()] += total
    assert counts == {150: 7257176 if opt.archive else 7251303, 258: 2195210,
                      270: 1336042, 280: 427834, 284: 723729, 290: 1326665}, counts
    print('PASS upper geometry', len(keys), 'groups, 8994 primary codes,', sum(counts.values()), 'boxes')


if __name__ == '__main__':
    main()
