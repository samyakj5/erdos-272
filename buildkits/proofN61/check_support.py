"""Enumerate the small pair argument, independently of any grid prices."""
from itertools import combinations
from math import gcd,lcm
from functools import lru_cache
if not __debug__:raise RuntimeError("Leave assertions enabled.")

def ap(X):
    return len(set(y-x for x,y in zip(sorted(X),sorted(X)[1:])))==1

def solve(k):
    D=lcm(*range(1,k-1))
    anchors={0,D}
    def hull(x):
        return set(range(min(x,0),max(x,D)+1,gcd(x,D)))-anchors
    possible=sorted({a*(D//d) for d in range(1,k-1)
                     for a in range(d+2-k,k-1)}-anchors)
    rows=[frozenset(X) for m in range(k-2)for X in combinations(possible,m)
          if all(hull(x)<=set(X) for x in X)]
    conflicts=[(i,j)for i,j in combinations(range(len(rows)),2)
               if not ap((rows[i]&rows[j])|anchors)]
    @lru_cache(None)
    def surplus(indices):
        for i,j in conflicts:
            if i in indices and j in indices:
                return max(surplus(indices-{i}),surplus(indices-{j}))
        matching={}
        def assign(i,seen):
            for x in rows[i]:
                if x in seen:continue
                seen.add(x)
                if x not in matching or assign(matching[x],seen):
                    matching[x]=i
                    return True
            return False
        num=sum(assign(i,set()) for i in indices)
        assert num==len(matching)==len(set(matching.values()))
        assert all(x in rows[i] for x,i in matching.items())
        return len(indices)-num
    excess=[]
    for cap in range(2,k):
        chosen=frozenset(i for i,S in enumerate(rows) if len(S)+2>=cap)
        excess.append(surplus(chosen)-2)
    print('Threshold',k,'positions',len(possible),'closed sets',len(rows),
          'incompatible pairs',len(conflicts),'upper bounds minus n',*excess)
    if k==5:
        assert len(rows)==12 and not conflicts and excess==[2,1,-2]
    if k==6:
        assert len(rows)==30 and len(conflicts)==20 and excess==[7,6,3,-2]
        left={i for i,X in enumerate(rows) if {-12,6}<=X}
        right={i for i,X in enumerate(rows) if {6,24}<=X}
        assert len(left)==len(right)==5 and len(left&right)==1
        assert all(i in left and j in left or i in right and j in right for i,j in conflicts)
        assert len(set.union(*[set(r) for r in rows]))==15
        for i,j in combinations(range(len(rows)),2):
            if i in left and j in left or i in right and j in right:assert(i,j)in conflicts
        fixed={-36:(-36,-24,-12),-24:(-24,-12,24),4:(-12,4,8),
               36:(-12,24,36),-6:(-6,6,18),-4:(-4,4,8),3:(3,6,9),
               6:(4,6,8),16:(4,8,16),8:(4,8,24),48:(24,36,48)}
        assert {frozenset(y) for y in fixed.values()}=={x for i,x in enumerate(rows)
                 if i not in left|right and len(x)==3}
        assert all(x in y for x,y in fixed.items()) and not {-12,24}&set(fixed)
for k in (5,6):solve(k)
print("PASS")
