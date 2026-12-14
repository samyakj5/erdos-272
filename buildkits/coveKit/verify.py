"""Recompute and check the finite sums in the section on k=2,3."""
from argparse import ArgumentParser
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

ROOT=Path(__file__).resolve().parent
ENV=dict(os.environ,GOMAXPROCS='1',CGO_ENABLED='0')
GO=['go','run']
PY=[sys.executable,'-IB','-u']
TARGETS={
    'window':GO+['Window.go'],
    'regular':PY+['regular.py'],
    'prices':PY+['prices.py'],
    'three':GO+['Three.go',*map(str,range(52,94))],
    'petal':GO+['Petal10.go',*map(str,range(22,52))],
    'long':PY+['long.py'],
    'pivot':GO+['Harbour.go',*map(str,range(52,92))],
    'small':PY+['run_small.py']
}


def distinct(mapping,key,item):
    if key in mapping:
        raise AssertionError(('duplicate',key))
    mapping[key]=item


def petal(lines):
    res,aux={},{}
    for line in lines:
        m=re.fullmatch(r'(aux|result) (\d+) 0 \[([0-9 ]+)\] \S+',line)
        assert m,line
        n=int(m[2])
        counts=list(map(int,m[3].split()))
        assert len(counts)==12 and not any(counts[9:])
        distinct(aux if m[1]=='aux' else res,n,counts)
    boards=set(range(22,52))
    assert res.keys()==aux.keys()==boards
    for n in boards:
        assert 0<aux[n][0]<res[n][0] and all(x<=y for x,y in zip(aux[n],res[n]))
    total=sum(v[0] for v in res.values())
    assert total==998363927
    assert [res[n][8] for n in sorted(boards)]==[220,138,37,39,11]+[0]*25
    return f"30 boards, {total} placements after elementary tests, no residual pivot"


def three(lines):
    res={}
    for line in lines:
        m=re.fullmatch(r'Result (\d+) \[([0-9 ]+)\] \S+',line)
        assert m,line
        n=int(m[1])
        counts=list(map(int,m[2].split()))
        assert len(counts)==7 and counts[-2:]==[0,0]
        distinct(res,n,counts)
    assert res.keys()==set(range(52,94))
    assert sum(v[0] for v in res.values())==486114651
    return f"42 boards, {sum(v[0] for v in res.values())} placements after elementary tests"


def pivot(lines):
    res,extra={},{}
    keys=[120100,118082,135065,150050,1120100,1118082,1135065,1150050]
    for line in lines:
        m=re.fullmatch(r'Harbour (\d+) (\d+) (\d+) \[([0-9- ]+)\] \S+',line)
        if m:
            n,key,total=map(int,m.groups()[:3])
            distinct(res,(n,key),total)
            continue
        m=re.fullmatch(r'TWO (\d+) (\d+) (\d+) (\d+) \[([0-9 ]+)\] \[([0-9 ]+)\]',line)
        assert m,line
        a=tuple(map(int,m.groups()[:4]))
        counters=tuple(map(int,m[5].split()))
        assert len(counters)==6 and not any(counters[3:])
        assert 0<=a[2]<=a[3]<a[0]
        distinct(extra,a,counters)
    assert res.keys()=={(n,k) for n in range(52,92) for k in keys}
    for n in range(52,92):
        counts=[res[n,k] for k in keys]
        assert counts[-1]==0 and counts==sorted(counts,reverse=True)
    stages=Counter((n,h) for n,h,c,p in extra)
    assert stages=={(52,4):14,(52,5):5,(53,4):13,(53,5):2,(54,4):1,(55,4):3}
    return "40 boards, 38 pivots requiring two disjoint edges"


def small(lines):
    outcomes={}
    for line in lines[:-1]:
        m=re.fullmatch(r'cove (\d+):(\d+) \[([0-9 ]+)\] unresolved 0 \S+',line)
        assert m,line
        n,h=int(m[1]),int(m[2])
        counts=tuple(map(int,m[3].split()))
        assert len(counts)==8 and counts[0]>=n*(n+1)//2 and counts[5]==0
        distinct(outcomes,(n,h),counts)
    tests={(n,h) for n in range(22,52) for h in range(4,n//2+2)}
    assert outcomes.keys()==tests
    total=tuple(map(sum,zip(*outcomes.values())))
    assert total==(66711195,1112059,1523676,5318,0,0,26562,6206)
    assert lines[-1]==f'SUMMARY 480 of 480 ACCEPTED {total}'
    positions=sum(n*(n+1)//2 for n,h in tests)
    return f"480 size pairs, {positions} anchor and pivot choices, no remaining case"


def check(name,path):
    lines=path.read_text(encoding='utf-8').splitlines()
    if name in ('petal','three','pivot','small'):
        return dict(petal=petal,three=three,pivot=pivot,small=small)[name](lines)
    if name=='window':
        assert lines==['Verified primitive and interval window estimates to 298 on 335246275 windows, normalized maximum 1520']
    if name=='prices':
        assert 'ideals 356' in lines and 'PASS' in lines
        assert '299 positions 4463 divisor lists, unit correction exactly for 4..28' in lines
        assert lines[-1]=='Verified the graph lower-bound table and the elementary estimate for h=k=3'
        assert 'Verified 1171 nonzero corrections on the small boards' in lines
    if name=='regular':
        assert lines==[
            "Preliminary 22..51 [('leaves', 25824), ('sizes', 743), ('triangle', 4)]",
            'Lower bounds on U 480 pairs of sizes',
            'Preliminary 52..299 [(0, 2701), (105, 47782), (110, 126), (115, 8), (120, 2)]',
        ]
    if name=='long':
        assert lines==[
            'Board range 52..121 size pairs 2190 direct tests 24 largest t 34 lists of blockers 329685',
            'Board range 122..299 size pairs 18334 direct tests 1773 largest t 25 lists of blockers 357014',
        ]
    return lines[-1]


def main():
    if not __debug__:
        raise RuntimeError("Run Python without -O.")
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('-j',type=int,default=1,help='workers for the small boards')
    parser.add_argument('--read-receipts',action='store_true',help='audit stored coverage only')
    parser.add_argument('--save',type=Path,help='retain fresh outputs here')
    parser.add_argument('parts',nargs='*',help='subchecks or all if omitted')
    args=parser.parse_args()
    assert args.j>0 and not (args.save and args.read_receipts)
    with TemporaryDirectory() as temp:
        work=(ROOT/'receipts') if args.read_receipts else (args.save or Path(temp))
        if not args.read_receipts:
            work.mkdir(parents=True,exist_ok=True)
        for name in args.parts or TARGETS:
            if name not in TARGETS:
                raise ValueError(name)
            path=work/(name+'.log')
            if not args.read_receipts:
                command=TARGETS[name]+([str(args.j)] if name=='small' else [])
                print('Computing',name,flush=True)
                with path.open('wb') as log:
                    subprocess.run(command,cwd=ROOT,check=True,env=ENV,stdout=log)
            print(name,check(name,path),flush=True)
    print('Receipts complete' if args.read_receipts else 'Checks passed')


if __name__=='__main__':
    main()

