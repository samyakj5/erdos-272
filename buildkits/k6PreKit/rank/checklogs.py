"""Check the unsharded numerical log against the full reflected pivot set."""
from pathlib import Path
import re,sys
if not __debug__:raise RuntimeError('assertions required')
a=Path(sys.argv[1]).read_text().splitlines()
b=Path(sys.argv[2]).read_text().splitlines()
assert a[:11]==b[:11]
assert b[11]=='input 8423' and b[-1]=='PASS direct least-progressions list and small-board exception coverage'
for i in range(6,12):
    x=a[i-1].split()
    y=b[i+6].split()
    assert [int(x[j]) for j in (1,3,5,7)]==[int(y[j]) for j in (1,3,5,7)]
    assert int(x[5])==[6,11,14,19,21,21][i-6]
assert 'Primitive split exceptions 5482' in a[11]
offset=12
cells={};flows={}
for n in range(53,34,-1):
    for p in range((n-1)//2,-1,-1):
        line=a[offset];offset+=1
        m=re.fullmatch(r'tested (\d+) (\d+) rectangles (\d+) flows (\d+)',line); assert m
        N,P,R,F=map(int,m.groups())
        assert (N,P)==(n,p) and R>=1 and R%2==1
        cells[n,p]=R;flows[n,p]=F
    m=re.fullmatch(r'verified (\d+) (\d+) (\d+) (\d+) (\d+)',a[offset]);offset+=1
    assert m
    N,S,T,Q,R=map(int,m.groups())
    assert N==n and S==15*n+12*((n-1)//5) and Q==(n+1)//2 and T>0
    assert R==sum(cells[n,p] for p in range(Q))
assert len(cells)==423 and sum(flows.values())==75
assert a[offset]=='PASS 35..53 rank argument 423 of 423 pivots in shard 0 1 75 flows'
assert a[-1]=='PASS short tariffs' and len(a)==offset+4
assert all(f==0 or n==53 for (n,p),f in flows.items())
print('Complete',len(cells),'pivots on 19 boards;',sum(cells.values()),'rectangles;',sum((r+1)//2 for r in cells.values()),'leaves')
print('Flows used at',[(n,p,f)for (n,p),f in flows.items() if f])
print('Paired lists agree. No duplicates or missing pivots.')

