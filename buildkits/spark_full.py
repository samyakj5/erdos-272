"""Check all assigned spark placements, including both diagnostic additions.

From the directory containing fourKit, on x86-64 Linux:
    python3 -ISBu spark_full.py fourKit
"""
import argparse
import csv
import ctypes
import hashlib
import importlib.util
import json
from pathlib import Path
import subprocess
import sys
import tempfile


CPP = '1cebea86a071e246510c5f6dafbd41ce70b15980470fcc89f7137c22b6d5df58'
PYTHON = '50c522cfe1889c55c9fec5b12424c306488f1340f7f773e104bcee0afd6d9b72'
ORDER = 'b1e813d1ddda9daddb907c7846a78d06819534e2ae83f2c5f137ad370166e7f3'


def read_source(path, digest):
    data = path.read_bytes()
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f'Source digest mismatch for {path.name}')
    return data


def placements(path):
    # Bind the mathematical inputs. No receipt column or historical log is used.
    keys = []
    with path.open(encoding='utf-8', newline='') as f:
        for row in csv.DictReader(f, delimiter='\t', strict=True):
            if row['driver'] != 'spark':
                continue
            n, h, c, lo, hi = (int(row[x]) for x in ('n', 'h', 'c', 'from', 'to'))
            if not (row['mode'] == 'overlap' and 24 <= n <= 30 and
                    5 <= h <= 8 and 0 <= 2*c < n and 0 <= lo <= hi < n):
                raise ValueError('Invalid spark placement')
            keys.extend((n, h, c, p) for p in range(lo, hi+1))
    keys.sort()
    data = (json.dumps(keys, separators=(',', ':')) + '\n').encode('ascii')
    if len(keys) != 7295 or len(set(keys)) != 7295 or hashlib.sha256(data).hexdigest() != ORDER:
        raise ValueError('Wrong spark assignment')
    return keys


def guarded(source):
    changes = [
        ('if(n>40||n<22', 'spark_written=false; spark_flags=0; if(n>40||n<22'),
        ('int worst[16];', 'int worst[16]={};'),
        ('worst[2]=x;', 'worst[2]=x; spark_written=true;'),
        ('worst[2]+=((d==2)?1000000:1000)*(100+100*r+j-b);', '''{
             const int inc=((d==2)?1000000:1000)*(100+100*r+j-b);
             if(!spark_written) spark_flags |= 1;
             if(inc<0 || worst[2]>2147483647-inc) spark_flags |= 2;
             else worst[2]+=inc;
           }''')
    ]
    for old, new in changes:
        if source.count(old) != 1:
            raise ValueError('Unexpected diagnostic source')
        source = source.replace(old, new)
    return '''static_assert(__INT_MAX__ == 2147483647);
static bool spark_written;
static int spark_flags = -1;
extern "C" int spark_report_flags() {
    const int flags = spark_flags;
    spark_flags = -1;
    return flags;
}
''' + source


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('kit', type=Path)
    args = parser.parse_args()
    if not (sys.platform == 'linux' and sys.version_info >= (3, 11) and
            __debug__ and sys.flags.isolated and sys.flags.no_site and
            sys.flags.dont_write_bytecode and ctypes.sizeof(ctypes.c_int) == 4):
        raise RuntimeError('Use python3 -ISBu on Linux, Python 3.11 or later')
    agents = args.kit / 'agents'
    spark = agents / 'pairs/gap22/quad/spark'
    cpp = read_source(spark / 'stairs.cpp', CPP).decode('utf-8')
    py = read_source(spark / 'check.py', PYTHON)
    keys = placements(agents / 'structure/four_packet/pivots.tsv')
    with tempfile.TemporaryDirectory(prefix='spark-full-') as t:
        tmp = Path(t).resolve()
        (tmp / 'stairs.cpp').write_text(guarded(cpp), encoding='utf-8')
        (tmp / 'check.py').write_bytes(py)
        subprocess.run(['g++', '-O3', '-shared', '-fPIC', '-std=c++17',
                        'stairs.cpp', '-o', 'libstairs.so'], cwd=tmp, check=True)
        spec = importlib.util.spec_from_file_location('spark_full_check', tmp / 'check.py')
        check = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(check)
        flags = check.lib.spark_report_flags
        flags.argtypes = []
        flags.restype = ctypes.c_int
        if flags() != -1:
            raise RuntimeError('Unexpected initial marker')
        for key in keys:
            status, count, _ = check.task(*key)
            bits = flags()
            if status != 1 or not 0 <= count <= 1_000_000 or bits != 0:
                raise RuntimeError((key, status, count, bits))
            print('CELL spark', *key, status, count, flush=True)
    print('PASS spark full', len(keys), 'read_before 0 overflow 0', flush=True)


if __name__ == '__main__':
    main()
