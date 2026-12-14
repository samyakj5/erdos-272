"""Check that the complete board, both sides of the exceptional split, and the witness passed."""
from pathlib import Path
from collections import Counter
import json,sys
if not __debug__:raise SystemExit("enable assertions")
base=Path(sys.argv[1]) if len(sys.argv)>1 else Path('.')
seen={}
ref=json.loads(Path('map21.json').read_text())
counts=Counter()
tails=[]
for line in (base/'replay.log').read_text().splitlines():
 r=line.split()
 if r[0]=='TAIL':
    assert len(r)==3 and -34<=int(r[2])<0
    tails.append(int(r[1]))
    continue
 assert r[0]=='VERIFIED' and len(r)==8,line
 q=r[1]
 assert q not in seen
 seen[q]=[r[7],r[6]]
 counts['nodes']+=int(r[2]);counts['classes']+=int(r[3])
assert sorted(tails)==list(range(3016))
assert seen==ref and set(map(int,seen))==set(range(-34,792))-{166}
assert (base/'empty.log').read_text().splitlines()==['checked 132097 636345 97847 0']
assert (base/'centers.log').read_text().splitlines()[-1]=='Covered 340 119114'
assert json.loads(Path('roots21.json').read_text())==json.loads(Path('branch166/roots21.json').read_text())
# Szabo's construction. No special treatment of singleton or two-point intersections needed here.
from itertools import combinations
c=10
F={frozenset(t+(c,)) for k in range(3) for t in combinations([x for x in range(21) if x!=c],k)}
for d in range(1,6):
 F.remove(frozenset([c-2*d,c,c+d]))
 F.remove(frozenset([c-d,c,c+2*d]))
 for a,b in [(-2,2),(-2,1),(-1,2)]:
    F.add(frozenset(range(c+a*d,c+b*d+1,d)))
assert len(F)==216 and all(0<=x<21 for A in F for x in A)
j=0
for a,b in combinations(F,2):
 v=sorted(a&b)
 assert v and len({y-x for x,y in zip(v,v[1:])})<=1
 j+=1
print('PASS n=21 size=216',j,'witness intersections,',len(seen)-34,'ordinary roots,',len(tails),'tail cases,',counts['nodes'],'nodes and',counts['classes'],'classes in the main proof. Root 166 passed separately.')
