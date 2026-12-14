"""Independent arithmetic check of coverage of the 280 through 299 logs."""
import re
from pathlib import Path
from itertools import product
from collections import Counter
if not __debug__: raise RuntimeError("Assertions required")
base=Path(__file__).resolve().parents[1]/'algebra'
shape=re.compile(r'Joint\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), H=(\d+), V=(\d+), through=False, branch=([12])\) (\d+) None [\d.]+')
total=Counter()
boxes=0
for a,b,lower,expected in [(280,283,6,427834),(284,289,7,723729),(290,299,7,1326665)]:
    lines=(base/f'cert{a}.log').read_text().splitlines()
    assert lines.pop()==f'Verified {a}–{b} {expected}'
    count=Counter()
    subtotal=work=cases=0
    pair=None
    for s in lines:
        if s.startswith('Trial '):
            tx=s.split()
            assert len(tx)==7 and tx[4:6]==['0','failures'] and (int(tx[1]),int(tx[2]))==pair
            assert work==int(tx[3]) and work>0
            subtotal+=work
            work=0
            pair=None
            continue
        m=shape.fullmatch(s)
        assert m,s
        n,N,k,K,h,H,r,z=map(int,m.groups())
        assert z>0 and n<=N and k==K and k<=h<=H
        assert pair is None or pair==(n,N)
        pair=n,N
        count.update(product(range(n,N+1),range(k,K+1),range(h,H+1),[r]))
        work+=z
        cases+=1
    assert pair is None and work==0 and subtotal==expected
    target=Counter((n,k,h,r) for n in range(a,b+1) for k in range(lower,15) for h in range(k,16) for r in (1,2))
    assert count==target,(count-target,target-count)
    total.update(count)
    boxes+=subtotal
    print(a,b,'parameter bands',cases,'board/k/h/branch choices',len(count),'boxes',subtotal)
assert boxes==2478228 and max(total.values())==1
print('All required cases occur exactly once.',len(total),'choices and',boxes,'boxes.')

