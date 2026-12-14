"""Compare the direct enumeration with every shape list used for n <= 59."""
import sys
from math import gcd, comb
from pathlib import Path
from itertools import combinations
from collections import Counter
if not __debug__:raise ValueError("Run with assertions enabled")
home=Path(__file__).resolve().parent
sys.path.insert(0,str(home.parent/'mid56'/'agents'/'algebra'/'check42'))
from portico5 import source, charges, EXACT, actual
from fabric2 import price
def v(X):
    B=set(X)
    return sum(not all(j in B for j in range(a,z+1,gcd(b-a,z-a))) for a,b,z in combinations(X,3))
def verify(path):
    seen={}
    summary={}
    for line in Path(path).read_text().splitlines():
        key,*parts=line.split()
        m,q,*Y=map(int,parts)
        if key=='S':
            assert len(Y)==2 and m not in summary and q==(7 if m==5 else comb(min(m,10)-1,2))
            summary[m]=Y[1]
            continue
        assert key=='E' and m==len(Y) and Y==sorted(set(Y)) and 0==Y[0]<Y[-1]<=58 and gcd(*Y)==1
        Y=tuple(Y)
        assert Y not in seen and v(Y)==q
        seen[Y]=q
    assert sorted(summary)==list(range(5,14)) and summary[13]==0
    assert all(z==sum(len(X)==m for X in seen) for m,z in summary.items())
    for k in [5,6]:
        A=charges(k)
        for X,z in seen.items():
            if len(X)==k and z<comb(k-1,2):assert X in A
    for h in range(6,11):
        q=comb(h-1,2)
        target={X:q-z for X,z in seen.items() if len(X)>=h and z<q}
        given=source(h)
        assert target=={X:z for X,z in given.items()if X[-1]<=58},(h,set(target)^set(given))
        assert actual(h)==EXACT[h]
        print('MATCH',h,len(target),max(X[-1] for X in target),price(59,EXACT[h]))
    print('PASS all primitive supports',summary)
if __name__=='__main__':verify(sys.argv[1])

