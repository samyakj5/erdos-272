"""Run individual split/pivot cases or list unresolved cases in Pulse logs."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import check
from time import monotonic
local={(22,5,1,p) for p in range(8,12)}|{(22,5,6,7)}
if sys.argv[1]=='--scan':
    found=set()
    for path in sorted(Path(sys.argv[2]).glob('*.log')):
        row=set()
        for s in path.read_text().splitlines():
            w=s.split()
            if not w:continue
            if w[0]=='OPEN':
                row.add(tuple(map(int,w[1:5])))
            if w[0]=='FAIL' and len(w)>=6:
                n,h,u,v,count=map(int,w[1:6])
                if count>len(row):
                    print('Capped Pulse log',path,'all centers in failed shard require replay',file=sys.stderr)
                    row.update((n,h,c,p) for c in range(u,(n+1)//2,v)for p in range(n))
        found.update(row)
    if '--skip-local' in sys.argv:found-=local
    for q in sorted(found):print(':'.join(map(str,q)))
    raise SystemExit
status=0
for s in sys.argv[1:]:
    n,h,c,p=map(int,s.split(':'))
    assert 22<=n<=40 and 5<=h<=10 and 0<=c<n and 0<=p<n
    t=monotonic()
    z,m,w=check.task(n,h,c,p)
    status|=int(z!=1)
    print('FIXED' if z==1 else 'UNRESOLVED',n,h,c,p,z,m,round(monotonic()-t,3),w if z!=1 else '-',flush=True)
raise SystemExit(status)
