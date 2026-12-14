"""Independently check the support table and its displayed representative assignments."""
from itertools import combinations
from math import gcd,lcm
if not __debug__: raise RuntimeError('Leave assertions enabled.')
for k in (5,6):
    d=lcm(*range(1,k-1))
    # Generate extras directly by choosing the separation t in steps,
    # and placing each end anywhere in a string of at most k-1 terms.
    universe={i*(d//t) for t in range(1,k-1)
              for left in range(k-1-t) for i in range(-left,k-1-left)}-{0,d}
    def closed(S):
        return all(set(range(min(0,z),max(z,d)+1,gcd(z,d)))<=S|{0,d} for z in S)
    rows=[frozenset(s) for j in range(k-2)for s in combinations(sorted(universe),j)
          if closed(set(s))]
    counts=[sum(len(S)==j for S in rows)for j in range(4)]
    assert counts==({5:[1,3,8,0],6:[1,3,8,18]})[k]
    def assign(choices,reps):
        assert len(set(reps))==len(reps)==len(choices)
        assert all(x in S for x,S in zip(reps,choices,strict=True))
    if k==5:
        assign([S for S in rows if len(S)==2],[-12,-6,12,-3,2,9,3,18])
        assert len(rows)-8==4
    else:
        first={S for S in rows if {-12,6}<=S}
        second={S for S in rows if {6,24}<=S}
        assert (len(first),len(second),len(first&second))==(5,5,1)
        for group,pair in [(first,{-12,6}),(second,{6,24})]:
            assert all(A&B==pair for A,B in combinations(group,2))
            q=sorted(pair|{0,d})
            assert len(set(b-a for a,b in zip(q,q[1:])))>1
        fixed=[S for S in rows if len(S)==3 and S not in first|second]
        reps=[-36,-24,4,36,-6,-4,3,6,16,8,48]
        extra=[{-12},{24},{6,18}]
        assert all(S in rows for S in extra)
        assign(fixed+extra,reps+[-12,24,18])
        assert len(rows)-len(first|second)-len(fixed)-len(extra)+2==9
        assert {-12,24}.isdisjoint(reps)
        assert all(-12 in S for S in first) and all(24 in S for S in second)
    print('k',k,'D',d,'counts by support size',*counts)
