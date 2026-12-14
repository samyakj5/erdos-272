"""Audit the twin-only logs from axes428.

Use python3 -IBu verify428.py /absolute/path/to/result_subdirectory [n ...].
The directory contains colon-separated *.log tasks and optionally ended.log.
"""
from pathlib import Path
from functools import lru_cache
from ast import literal_eval
from collections import Counter
import re
import sys

HERE=Path(__file__).resolve().parent
def check(test,*info):
    if not test:
        raise ValueError(" ".join(map(str,info)))

@lru_cache(None)
def threshold(n,p):
    # Direct enumeration checks block401.geometry.
    cost=12*n-64
    for d in range(2,n):
        byresidue=[0]*d
        for a in range(p+1):
            for b in range(a+3*d,n,d):
                if b>=p:
                    byresidue[a%d]+=1
        cost+=max(byresidue)
    return n*(n-1)//2+(n+3)//4-cost

def empty(n):
    for p in range(n):
        check(threshold(n,p)>=0,"empty threshold",n,p)
    return 0

def geometries(n):
    # All nonempty ordinary unions, with pivot chosen up to reflection.
    for o in range(n-2):
        byarm={}
        for A in range(1,(n+1-o)//2+1):
            T=n+1-o-A
            available=sum(i+j+1>=3 for i in range(A) for j in range(T))
            for L in range(o+1):
                if A==T and 2*L>o:
                    continue
                if available>max(0,threshold(n,L+A-1)):
                    byarm.setdefault(A,[]).append((n,o,A,L))
        batch=[]
        for A in byarm:
            batch.extend(byarm[A])
            if len(batch)>=6:
                yield (n,o,batch[0][2],A),batch
                batch=[]
        if batch:
            yield (n,o,batch[0][2],batch[-1][2]),batch

def records(file,task,rows):
    lines=file.read_text().splitlines()
    check(bool(lines),file,"empty")
    seen=[]
    natives=0
    for line in lines[:-1]:
        if line.startswith('progress '):
            continue
        m=re.fullmatch(r'done (\d+) (\d+) (\d+) (\d+) PASS (\{.*\}) \(\) [\d.]+',line)
        check(m,file,line)
        row=tuple(map(int,m.groups()[:4]))
        counts=literal_eval(m[5])
        check(isinstance(counts,dict) and all(isinstance(v,int) and v>=0 for v in counts.values()),file,line)
        check(all(re.fullmatch('pass|native|miss-?[0-9]+',k) for k in counts),file,line)
        passed=counts.get('pass',0)
        calls=counts.get('native',0)
        # Exact successful binary subdivision may prune an empty child by the
        # short-axis constraint. Counts need not satisfy calls=2*passed-1.
        check(calls>0 and passed>0 and sum(counts.values())==2*calls,file,line)
        natives+=calls
        seen.append(row)
    check(Counter(rows)==Counter(seen),file,"missing or duplicated geometry")
    final=lines[-1].split()
    check(len(final)==9 and final[:8]==['total',*map(str,task),'PASS',str(len(rows)),'0'],file,lines[-1])
    return natives

def verify(results,n,subdir='twins428',script='axes428.py'):
    check(30<=n<=32,"board",n)
    directory=Path(results)/subdir
    launch=directory/'launch.sh'
    if launch.exists():
        check(script in launch.read_text(),launch,script)
    status=directory/'ended.log'
    finished={}
    if status.exists():
        for line in status.read_text().splitlines():
            args=line.split()
            if args and args[0].startswith(f'{n}:'):
                check(len(args)==4 and args[0] not in finished,status,line)
                finished[args[0]]=int(args[1])
    tasks=positions=calls=0
    sparse=empty(n)
    for task,rows in geometries(n):
        key=':'.join(map(str,task))
        if status.exists():
            check(finished.get(key)==0,directory,key,"missing or unsuccessful")
        calls+=records(directory/(key+'.log'),task,rows)
        tasks+=1
        positions+=len(rows)
    return tasks,positions,calls,sparse

def main(argv):
    root=Path(argv[0])
    boards=list(map(int,argv[1:])) or list(range(30,33))
    errors=0
    for n in boards:
        try:
            tasks,positions,calls,sparse=verify(root.parent,n,subdir=root.name)
        except (ValueError,OSError,SyntaxError) as exc:
            print("INCOMPLETE",n,str(exc))
            errors+=1
        else:
            print("PASS",n,"k4 h4 j1 twins","groups",tasks,"geometries",positions,
                  "calls",calls,"additional_empty_pivots",sparse)
    if errors:
        raise SystemExit(1)
    print("verified",len(boards),"boards",*boards)

if __name__=='__main__':
    main(sys.argv[1:])
