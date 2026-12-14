"""Independent replay schedule for the second and third witness alternatives.

Use --list for board commands. --first and --last select a closed interval.
With neither --list nor --check, run every assigned case and verify the output.
"""
import argparse, ast, subprocess, sys
from collections import defaultdict
from pathlib import Path
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home))
import low80
if not __debug__:raise RuntimeError('assertions required')
methods=('ray','grain','expanse','sum','cape','cove','halves')
def assignments(path):
    jobs=defaultdict(list)
    lookup={}
    for line in path.read_text().splitlines():
        if not line or line.startswith('#'):continue
        n,k,h,j,w,b=line.split()
        assert w in methods
        n,k,h,j,b=map(int,(n,k,h,j,b))
        assert b>0 and j in (2,3)
        key=(n,k,h,j)
        assert key not in lookup
        lookup[key]=(w,b)
        jobs[n,w].append(1000*k+10*h+j)
    want={(n,k,h,j)for n in range(60,80)for k in (5,6)for h in range(k,11)for j in (2,3)}
    if set(lookup)!=want:
        raise ValueError(('Missing', sorted(want-set(lookup)), 'Unexpected', sorted(set(lookup)-want)))
    assert len(want)==440
    return lookup,jobs
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--plan',type=Path,default=home/'j23plan.txt')
    p.add_argument('--first',type=int,default=60)
    p.add_argument('--last',type=int,default=79)
    p.add_argument('--list',action='store_true')
    p.add_argument('--check',action='store_true')
    p.add_argument('--strict',action='store_true',help='also require historical box counts')
    a=p.parse_args()
    assert 60<=a.first<=a.last<=79
    lookup,jobs=assignments(a.plan)
    wanted={key for key in lookup if a.first<=key[0]<=a.last}
    if a.check:
        for lo,hi in [(60,69),(70,79)]:
            for w in methods:
                cells=[v for (n,k,h,j),(name,v) in lookup.items() if lo<=n<=hi and name==w]
                if cells:print('Method',lo,hi,w,len(cells),sum(cells))
        print('Assignment',len(lookup),sum(b for _,b in lookup.values()))
        return 0
    seen=set()
    boxes=0
    for (n,w),cases in sorted(jobs.items()):
        if not a.first<=n<=a.last:continue
        args=['-IBu','low80.py','--worker',w,'--budget','500000',str(n),*map(str,sorted(cases))]
        if a.list:
            print('python3',*args)
            continue
        with subprocess.Popen([sys.executable,*args],cwd=home,stdout=subprocess.PIPE,text=True)as task:
            for line in task.stdout:
                print(line.rstrip(),flush=True)
                if not line.startswith('PASS '):continue
                _,N,K,H,J,worker,count,elapsed,stats=line.split(' ',8)
                key=tuple(map(int,(N,K,H,J)))
                assert key in wanted and key not in seen
                assert worker==w==lookup[key][0]and int(N)==n
                d=ast.literal_eval(stats)
                assert int(count)==d['boxes']>0
                assert d['checked4']==low80.target4(*key,w)
                if a.strict:assert int(count)==lookup[key][1]
                boxes+=int(count)
                seen.add(key)
            if task.wait()!=0:raise RuntimeError(('uncertified run',n,w))
    if not a.list:
        assert seen==wanted
        print('Verified',len(seen),'of',len(wanted),'boxes',boxes)
    return 0
if __name__=='__main__':sys.exit(main())
