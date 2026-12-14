"""Capacity of paired intersections through fixed positions."""
from itertools import combinations
from functools import cache
def peak(mask=511):
    # vertices -2 -1 2 3, -.5 .5 1.5, 1/3 2/3
    edges={1<<i|1<<j for i,j in ((0,1),(1,2),(2,3),(4,5),(5,6),(7,8))}
    ok=edges|{0,2,4,32}
    def allowed(m):
        return all(any(t&m==t and t>>i&1 for t in ok) for i in range(9)if m>>i&1)
    V=[m for m in range(512)if not m&~mask and m.bit_count()>=3 and allowed(m)]
    W=[m.bit_count()-2 for m in V]
    E=[sum(1<<j for j,b in enumerate(V[:i])if a&b in ok)for i,a in enumerate(V)]
    @cache
    def rec(U):
        if not U:return 0
        return max(W[i]+rec(E[i]&U) for i in range(U.bit_length())if U>>i&1)
    z=rec((1<<len(V))-1)
    return z,len(V)
if __name__=='__main__':
 import sys
 from pathlib import Path
 sys.path.insert(0,str(Path(__file__).resolve().parent))
 from auditTail10 import audit
 if not __debug__:raise RuntimeError('Run with assertions')
 overhead=max((peak(mask)[0]-mask.bit_count(),mask)for mask in range(512))
 print('worst',overhead)
 assert overhead[0]==4
 for row in combinations(range(9),6):
    if any(j-i==4 and (i>row[0] or j<row[-1])for i,j in combinations(row,2)):continue
    shifts=[i for i in row if i+2 in row]
    assert max(shifts,default=0)-min(shifts,default=0)>1
 assert audit(7,2,38)==30
 print('Joint charging checks finished.')
