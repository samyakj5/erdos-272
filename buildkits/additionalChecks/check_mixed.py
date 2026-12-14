"""Extra mixed-price checks. Use python3 -IBu check_mixed.py PATH/TO/middleCore."""
import ast
from itertools import combinations
from math import comb, gcd
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Enable assertions.")
if len(sys.argv) != 2:
    raise SystemExit("Give the middleCore directory.")
base = Path(sys.argv[1]).resolve() / "agents" / "algebra"
sys.path.insert(0, str(base))
import gridpaper
import maple72
import fabric2

def private(P):
    X = set(P)
    return sum(any(t not in X for t in range(a + d, c, d))
               for a,b,c in combinations(P,3) for d in [gcd(b-a,c-b)])

def lengths(P):
    X = set(P)
    length = dict.fromkeys(P,1)
    for a,b in combinations(P,2):
        u = b
        while u in X:
            u += b-a
        for z in range(a,u,b-a):
            length[z] = max(length[z], (u-a)//(b-a))
    return length

for h,lower in enumerate((2,4,6,11,14,19),3):
    core = tuple(range(1,h+1))
    on_grid = min(private((-j,)+core) for j in range(1,h))
    assert min(on_grid,comb(h,2)-h//2) >= lower, (h,on_grid,lower)

# For (6,4), (7,4) and (8,4) the denominator tail gives 8,16 and 30.
for m,lower in ((6,8),(7,16),(8,30)):
    def A(j):
        s,b = divmod(m,j)
        return j*comb(s,2)+b*s
    assert comb(m,3)-A(2)-2*A(3) >= lower

for L,f,q,bound in ((5,2,21,14),(5,3,32,24),(6,2,32,24)):
    records = gridpaper.audit(L,f,q)
    assert min((p for p,_ in records),default=q) >= bound, (L,f,bound)
    for p,Y in records:
        P = fabric2.norm(tuple(range(1,L+1))+tuple(Y))
        assert len(P)==L+f and private(P)==p and max(lengths(P).values())==L
    if (L,f)==(5,2):
        assert gridpaper.audit(L,f,16)==[(p,Y) for p,Y in records if p<16]
print("PASS mixed raw minima", flush=True)

tree = ast.parse((base/"alder.py").read_text())
literal, = (ast.literal_eval(st.value) for st in tree.body
            if isinstance(st,ast.Assign) and len(st.targets)==1
            and isinstance(st.targets[0],ast.Name) and st.targets[0].id=="BOOK72")
C = maple72.charges72()
assert C
for P,charge in C.items():
    D = lengths(P)
    m = len(P)
    f = m-max(D.values())
    assert m>=8 and f>=1 and P[0]==0 and gcd(*P)==1 and P[-1]>=8
    assert C[tuple(P[-1]-z for z in P[::-1])]==charge>0
    pay = min(3*private(P[a:b])+8*sum(min(5,m-D[z]) for z in P[:a]+P[b:])
              for a in range(5) for b in range(m-4+a,m+1))
    assert charge==(40 if f==1 else 72)-pay
book = fabric2.pack(C)
assert book==literal, (book,literal)
print("PASS mixed BOOK72",len(C),max(P[-1] for P in C),book,flush=True)
