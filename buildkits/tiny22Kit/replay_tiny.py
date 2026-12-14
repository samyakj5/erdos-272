"""Rebuild and run all 38 checks for boards of sizes 22 through 24."""
from pathlib import Path
import importlib.util
import json
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location('verify_tiny', root / 'verify_tiny.py')
audit = importlib.util.module_from_spec(spec)
spec.loader.exec_module(audit)


def execute(folder, filename, key):
    command = [sys.executable, '-IBu', str(folder / filename), key]
    data = subprocess.run(command, check=True, stdout=subprocess.PIPE).stdout
    audit.check(data.endswith(b'\n'), 'incomplete output', key)
    return audit.normalize(data.decode('ascii').splitlines())


def replay():
    expected = json.loads((root / 'boards22-24.json').read_text())
    audit.ledger(expected)
    with tempfile.TemporaryDirectory() as temp:
        folder = Path(temp) / 'tiny'
        folder.mkdir()
        for name in audit.SOURCES:
            if name not in ('forms24.txt', 'forms.log'):
                (folder / name).write_bytes((root / 'tiny' / name).read_bytes())
        subprocess.run(['bash', str(folder / 'build.sh')], check=True)
        actual = {}
        for n in audit.BOARDS:
            jobs = [(f'{n}m', 'arched.py', str(n))]
            jobs += [(f'{n}:{p}', 'run.py', f'{n}:{p}') for p in audit.pivots(n)]
            for key, filename, arg in jobs:
                print('Checking', key, flush=True)
                actual[key] = execute(folder, filename, arg)
                audit.check(actual[key] == expected[key], 'different computation record', key)
        audit.verify(folder, actual)
    print('PASS 38 fresh native checks and the arithmetic audit')


if __name__ == '__main__':
    replay()
