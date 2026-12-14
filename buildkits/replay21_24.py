"""Offline verifier. Place beside tinyKit/, tiny22Kit/ and tiny22Kit.sha256."""
from hashlib import sha256
import os
from pathlib import Path
import resource
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
A = ROOT / 'tinyKit'
B = ROOT / 'tiny22Kit'
MANIFEST21 = '4809e2b444acdd3914eda66f58d59668733fb6da049962df17a52b61683b36a4'
MANIFEST22 = 'c40b9581b8c568c19e2b85d0a12bf97520fe7e76c29163a049adfbdd3ec5f9db'
NORMAL = 'PASS normalized SHA-256 22fae50fb722a76d4e239990b8aadf8bb8be53994ac48a174c452cd10d6977d2'
LAST21 = ('PASS n=21 size=216 23220 witness intersections, 791 ordinary roots, 3016 tail cases, '
          '386629 nodes and 94147979 classes in the main proof. Root 166 passed separately.')


def require(ok, what):
    if not ok:
        raise SystemExit(f'Check failed: {what}')


def plain(path):
    require(path.is_file() and path.resolve() == path, path)


def manifest(path, pin):
    plain(path)
    data = path.read_bytes()
    require(sha256(data).hexdigest() == pin, path)
    return dict((name, digest) for digest, name in
                (s.split('  ') for s in data.decode('ascii').splitlines()))


def files(base, pins):
    for name, digest in pins.items():
        path = base / name
        plain(path)
        require(sha256(path.read_bytes()).hexdigest() == digest, path)


def run(folder, *args, **kwargs):
    print('Running', *args, flush=True)
    proc = subprocess.run(args, cwd=folder, stdout=subprocess.PIPE, check=True, **kwargs)
    text = proc.stdout.decode('utf-8')
    print(text, end='', flush=True)
    return text.splitlines()


def twenty_one(tmp):
    pins = manifest(A / 'sources.sha256', MANIFEST21)
    selected = {n: d for n, d in pins.items()
                if n in ('board21.json', 'check21.py')
                or (n.startswith('certified21/') and not n.endswith('.md'))}
    require(len(selected) == 15, 'board 21 input list')
    files(A, selected)
    proof = A / 'certified21'
    for line in (proof / 'jobs21.txt').read_text().splitlines():
        _, name = line.split()
        plain(proof / name)
    audit = run(A, 'python3', '-IB', 'check21.py', '--hash-evidence')
    require(audit.count('PASS uncompressed evidence hashes 2395185679 bytes') == 1, 'hashes')
    # Use a temporary Go build cache and user configuration, with local go run only.
    env = dict(os.environ, GOENV='off', HOME=str(tmp), GOCACHE=str(tmp/'gocache'),
               GOPATH=str(tmp/'go'), XDG_CONFIG_HOME=str(tmp/'config'), GOFLAGS='',
               GOMAXPROCS='2')
    checked = run(A, 'bash', 'certified21/replay.sh', env=env)
    require(checked == [LAST21], '21-point verification and witness')


def twenty_two_to_four(tmp):
    pins = manifest(ROOT / 'tiny22Kit.sha256', MANIFEST22)
    require(len(pins) == 25 and all(n.startswith('tiny22Kit/') for n in pins), '22–24 input list')
    require(set(pins) == {p.relative_to(ROOT).as_posix() for p in B.rglob('*') if p.is_file()},
            'unexpected or missing tiny22Kit file')
    files(ROOT, pins)
    _, hard = resource.getrlimit(resource.RLIMIT_STACK)
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2, hard))
    first = run(B, 'python3', '-IBu', 'verify_tiny.py')
    require(first.count(NORMAL) == 1, 'stored transcript')
    exe = tmp / 'check_residual'
    run(B, 'c++', '-std=c++17', '-O2', '-fsanitize=undefined', '-fno-sanitize-recover=all',
        'residual/last.cpp', '-o', str(exe))
    with (B / 'residual/last.in').open('rb') as inp:
        rows = subprocess.run([exe], cwd=B, stdin=inp, stdout=subprocess.PIPE, check=True).stdout
    require(rows == (B / 'residual/last.out').read_bytes(), 'twelve-witness comparison')
    keys = []
    for line in rows.splitlines():
        values = list(map(int, line.split()))
        require(len(values) == 9 and values[0] in (10, 11), 'residual format')
        keys.append(tuple(values[:2]))
    require(len(keys) == len(set(keys)) == 12, 'twelve distinct keys')
    print('Checked residual input', flush=True)
    fresh = run(B, 'python3', '-IBu', 'replay_tiny.py')
    expected = [f'Checking {n}{s}' for n in (22, 23, 24)
                for s in ['m'] + [f':{p}' for p in range((n+1)//2)]]
    require([s for s in fresh if s.startswith('Checking ')] == expected, '38 ordered checks')
    require(fresh.count(NORMAL) == 1, 'fresh transcript')
    require(fresh[-1:] == ['PASS 38 fresh native checks and the arithmetic audit'], 'fresh replay')


if __name__ == '__main__':
    require(len(sys.argv) == 1, 'no arguments expected')
    require(__debug__ and sys.version_info >= (3, 11) and sys.maxsize >= 2**63-1, '64-bit Python 3.11+')
    with tempfile.TemporaryDirectory() as folder:
        work = Path(folder).resolve()
        os.environ['TMPDIR'] = str(work)
        twenty_one(work)
        twenty_two_to_four(work)
    print('PASS n=21 and the common-pair cases for n=22,23,24')
