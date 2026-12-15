"""Check the public run logs. This does not execute the mathematical tests."""
from datetime import datetime
from pathlib import Path
from hashlib import sha256
import json

ROOT = Path(__file__).resolve().parents[1]


def require(ok, label):
    if not ok:
        raise ValueError(label)


SUBLOGS = {"05-prices":"","05-core":"","05-nine":"","09-band0":"parts_sha256:0","09-band1":"parts_sha256:1","09-band2":"parts_sha256:2","09-band3":"parts_sha256:3","09-band4":"parts_sha256:4","09-band5":"parts_sha256:5","09-band6":"parts_sha256:6","09-band7":"parts_sha256:7","10-audit":"audit_sha256","10-progress":"progress_sha256","10-index":"index_sha256","10-03229":"","10-04180":"","12-endpoint":"endpoint_crosscheck_sha256","12-ledger":"five_ledger_sha256","16-run":"run_sha256","16-audit":"audit_sha256","16-independent":"independent_sha256","17-kernel":"kernel_replay_sha256","18-kernel":"kernel_replay_sha256"}


def main():
    docs = ROOT / 'docs'
    record = json.loads((docs / 'replay-numerical.json').read_bytes())
    files = json.loads((ROOT / 'FILES.json').read_bytes())
    rows = record['results']
    require(record['discrepancies'] == [] and len(rows) == 18, 'Wrong checkpoint')
    require(len({r['component'] for r in rows}) == 18, 'Duplicate group')
    require(record['release_archives_sha256_and_bytes'] == files['assets'], 'Release data changed')
    kits = {k: v for k, v in files['files'].items() if k.startswith('buildkits/')}
    encoded = json.dumps(kits, sort_keys=True, separators=(',', ':')).encode()
    require(len(kits) == 20477 and sha256(encoded).hexdigest() == record['buildkits_sha256'],
            'Different computational inputs')
    extra = {i: [] for i in range(1, 19)}
    for stem, field in SUBLOGS.items():
        i = int(stem[:2])
        path = 'docs/logs/' + stem + '.txt'
        data = (ROOT / path).read_bytes()
        digest = sha256(data).hexdigest()
        require(files['files'][path] == [digest, len(data), None], path)
        if field:
            key, _, index = field.partition(':')
            original = rows[i-1][key]
            if index:
                original = original[int(index)]
            require(original == digest, 'Changed child log ' + stem)
        extra[i] += data.decode('utf-8').splitlines()
    unchanged = 0
    for i, r in enumerate(rows, 1):
        name = f'docs/logs/{i:02d}.txt'
        b = (ROOT / name).read_bytes()
        lines = b.decode('utf-8').splitlines()
        digest = sha256(b).hexdigest()
        require(files['files'][name] == [digest, len(b), None], name)
        require(type(r['exit_code']) is int and r['exit_code'] == 0, name)
        require(datetime.fromisoformat(r['started_utc']) <= datetime.fromisoformat(r['finished_utc']), name)
        require(r['matched_lines'] and all(line in lines + extra[i] for line in r['matched_lines']), name)
        if i > 1:
            require(lines[0].startswith('BEGIN ') and lines[-1].startswith('SUCCESS '), name)
            require(lines[0].split()[1] == lines[-1].split()[1], name)
        same = digest == r['transcript_sha256']
        unchanged += same
        print(i, r['component'], 'original' if same else 'normalized')
    print(f'{len(rows)} logged checks matched, {unchanged} byte-identical logs.')
    print('This compares the published evidence. See REPLAY.md to run the computations.')


if __name__ == '__main__':
    main()
