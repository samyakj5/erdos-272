"""Validate redtide.cutrate at q=21,32 against the primitive shortfalls.

Use Python 3.11+ with assertions. The only argument is the middleCore kit.
No solver modules or search drivers are invoked.
"""
import ast
from pathlib import Path
import sys
from itertools import combinations
from math import gcd

if not __debug__:
    raise RuntimeError("Enable assertions")
if len(sys.argv) != 2:
    raise SystemExit("Supply one path to the middleCore kit")
directory = Path(sys.argv[1]).resolve() / "agents" / "algebra"
sys.path.insert(0, str(directory))
import fabric2

module = ast.parse((directory / "redtide.py").read_text())
(function,) = (f for f in module.body if isinstance(f, ast.FunctionDef) and f.name == "cutrate")
(stmt,) = (s for s in function.body if isinstance(s, ast.Assign))
assert len(stmt.targets) == 1 and stmt.targets[0].id == "table"
assert isinstance(stmt.value, ast.Subscript) and stmt.value.slice.id == "q"
actual = ast.literal_eval(stmt.value.value)
assert set(actual) == {21, 32}

def longest(P):
    S = set(P)
    length = 0
    for a,b in combinations(P,2):
        d = b-a
        z = b+d
        while z in S:
            z += d
        length = max(length,(z-a)//d)
    return length

def private(P):
    S = set(P)
    count = 0
    for x,y,z in combinations(P,3):
        d = gcd(y-x,z-y)
        count += any(t not in S for t in range(x+d,z,d))
    return count

def exception_rate(size, core, q):
    if size == 7 or q == 21:
        return 15 if core+1 == size else 21
    return 21 if core+1 == size else 32

charges = {21:{},32:{}}
for (size, core, P), nominal_shortfall in fabric2.data().items():
    assert len(P) == size and longest(P) == core and P[0] == 0 and gcd(*P) == 1
    v = private(P)
    assert nominal_shortfall > 0
    for q in (21,32):
        amount = exception_rate(size,core,q)-v
        if amount > 0:
            charges[q][P] = max(charges[q].get(P,0),amount)

def at(row,b):
    return row[min(b,len(row)-1)]

for q in (21,32):
    costs = charges[q]
    assert all(costs[tuple(P[-1]-a for a in P[::-1])] == w for P,w in costs.items())
    table = fabric2.pack(costs)
    assert len(table) == 2*max(P[-1] for P in costs)+2
    target = actual[q]
    bad = [(b,at(table,b),at(target,b)) for b in range(max(len(table),len(target))) if at(table,b)>at(target,b)]
    print("q",q,"exceptional shapes",len(costs),"regenerated",table,flush=True)
    assert not bad, ("insufficient literal table",q,bad)
    for n in range(42,150):
        assert fabric2.price(n,table) <= sum(at(target,1+(n-1)//g) for g in range(1,n))
    print("PASS",q,"identical" if table==target else "pointwise sufficient",flush=True)
