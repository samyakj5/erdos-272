"""Build the small-board verifier and test 480 pairs (n,h)."""
from concurrent.futures import ThreadPoolExecutor, as_completed
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,GOMAXPROCS='1',CGO_ENABLED='0',V='2',DETAIL='0')


def run_one(binary,n,h):
    task=f'{n}:{h}'
    t=subprocess.run([binary,task],env=ENV,capture_output=True,text=True)
    match=re.fullmatch(r'cove '+task+r' \[([0-9 ]+)\] unresolved 0 (\S+)\n',t.stdout)
    if t.returncode or not match:
        raise RuntimeError(f"unresolved {task}\n{t.stdout}{t.stderr}")
    fields=tuple(map(int,match.group(1).split()))
    assert len(fields)==8 and fields[0]>=n*(n+1)//2 and fields[5]==0
    return fields,t.stdout.rstrip()


def main(jobs):
    pairs=sorted(((n,h) for n in range(22,52) for h in range(4,n//2+2)),key=lambda q:(q[1],-q[0]))
    assert len(pairs)==480 and jobs>=1
    with tempfile.TemporaryDirectory() as folder:
        binary=Path(folder)/'cove'
        src=sorted((ROOT/'cove').glob('*.go'))
        subprocess.run(['go','build','-o',binary,*src],env=ENV,check=True)
        with ThreadPoolExecutor(jobs) as pool:
            pending=[pool.submit(run_one,binary,n,h) for n,h in pairs]
            counts=[]
            for task in as_completed(pending):
                count,line=task.result()
                print(line,flush=True)
                counts.append(count)
    print('SUMMARY',len(counts),'of',len(pairs),'ACCEPTED',tuple(map(sum,zip(*counts))),flush=True)


if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled.")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 1)

