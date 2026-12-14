"""Serial, offline reproduction from the directory containing replay79 and proofN61."""
from hashlib import sha256
from pathlib import Path
import os
import re
import subprocess
import sys

BASE = Path(__file__).resolve().parent
KIT = BASE / 'replay79'
SUPPORT = BASE / 'proofN61'
READER = BASE / 'check660.py'
MANIFEST_SHA = '85f353d7d0b422efe25032cc55bae28cc159256a9301845f30d650da52fe57a4'
READER_SHA = '83a5ff28605ac55b8e8930d7ae7085ccd1d2c512e8c12bd564d1c7fc6e85296a'

def require(condition, message):
    if not condition:
        raise RuntimeError(message)

def digest(path):
    require(path.is_file() and not path.is_symlink(), str(path))
    return sha256(path.read_bytes()).hexdigest()

def verify_sources():
    require(digest(READER) == READER_SHA, 'independent reader mismatch')
    manifest = KIT / 'SHA256SUMS'
    require(digest(manifest) == MANIFEST_SHA, 'different replay79 release')
    expected = {'SHA256SUMS': MANIFEST_SHA}
    for line in manifest.read_text('ascii').splitlines():
        value, name = line.split('  ')
        require(name not in expected, name)
        expected[name] = value
    actual = {}
    require(not KIT.is_symlink(), 'symlinked replay79')
    for path in KIT.rglob('*'):
        require(not path.is_symlink(), str(path))
        if not path.is_dir():
            actual[path.relative_to(KIT).as_posix()] = digest(path)
    require(expected == actual, 'unexpected, changed or omitted replay79 file')

def main():
    require(len(sys.argv) == 2, 'usage: python3 -IBu verify79.py NEW_RESULT_PATH')
    require(__debug__ and sys.version_info >= (3,11) and sys.platform == 'linux'
            and sys.maxsize > 2**32, '64-bit Linux Python 3.11+ with assertions required')
    verify_sources()
    out = Path(sys.argv[1]).resolve()
    require(not out.is_relative_to(KIT) and not out.is_relative_to(SUPPORT),
            'keep results outside both source trees')
    out.mkdir(mode=0o700)
    fresh = out / 'fresh'
    env = dict(os.environ, LC_ALL='C', UBSAN_OPTIONS='halt_on_error=1')

    def phase(name, *args):
        print('Starting', name, flush=True)
        with (out / (name+'.out')).open('xb') as log, (out / (name+'.err')).open('xb') as err:
            subprocess.run([sys.executable, '-IBu', *args], env=env, check=True,
                           stdin=subprocess.DEVNULL, stdout=log, stderr=err)
        errors = (out / (name+'.err')).read_bytes()
        if name == 'run':
            require(re.fullmatch(rb'(tested [1-9][0-9]* primitive candidates, retained 312 signed patterns\n){2}',
                                 errors), 'unexpected replay diagnostics')
        else:
            require(not errors, 'unexpected diagnostics in '+name)
        return (out / (name+'.out')).read_text().splitlines()

    a = phase('counts', SUPPORT/'support_counts.py')
    require(a == ['k 5 D 6 counts by support size 1 3 8 0',
                  'k 6 D 12 counts by support size 1 3 8 18'], 'support counts')
    b = phase('support', SUPPORT/'check_support.py')
    require(len(b) == 3 and b[-1] == 'PASS', 'short support bounds')
    run = phase('run', KIT/'replay.py', 'run', fresh)
    audit = phase('audit', KIT/'replay.py', 'audit', fresh)
    tail = ['Checked 684 fresh output files with 11071785 boxes.',
            'Matched all 660 comparisons including the margin calculation.']
    require(run[-2:] == audit[-2:] == tail, 'incomplete replay')
    for line in ['Verified the exceptional allowances at 5, 6 and 7.',
                 'Verified 61 roots, 312 primitive patterns, 58 and 144 positive weights. Maximum fees 75 and 140.',
                 'PASS 312 primitive signed patterns, 104 positive, maximum total fee 66',
                 'Verified 7 33 entries.', 'Verified 8 36 entries.']:
        require(run.count(line) == 1, line)
    independent = phase('independent', READER, KIT, '--fresh', fresh)
    passed = 'PASS 660/660 schedule and support checks, full replay receipts matched.'
    require(independent.count(passed) == 1, 'independent audit')
    verify_sources()
    print(*tail, passed, sep='\n')

if __name__ == '__main__':
    main()
