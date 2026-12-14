"""Check every exact singleton left by a completed sweep123 or sweep128."""
import sys
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parent))
import balcony144 as d
import re
from time import perf_counter

def verify(path,engine=d):
    assert __debug__
    rows=Path(path).read_text().strip().splitlines()
    end=rows[-1]
    match=re.fullmatch(r"FAIL (\d+) 4 4 ([123]) (\d+) \('leaves', (\d+)\) ([\d.]+) (\{.*\})",end)
    assert match,end
    n,j,boxes,count=map(int,match.groups()[:4])
    assert 42<=n<=69 and 1<=j<=3 and boxes>count>0
    pending=[x for x in rows if x.startswith('leaf ')]
    assert len(pending)==count
    engine.flank.stepcosts=engine.steps128
    B=engine.march.Slender(n,n,4,4,4,4,False,min(2,j),j==3)
    proof=Counter()
    start=perf_counter()
    for line in pending:
        m,o,z,e,a,q=map(int,line.split()[1:7])
        assert m==n and q==j
        D=o*(2*n+2-o)+4*(z+e)+a*a
        G=engine.lower.Geo(D,o,o,z,z,e,e,a,a)
        goal=(B.budget4()+D)//4
        v=engine.gates(B,G,early=goal)
        if v[0]>goal:
            print('unresolved',line,goal,v,flush=True)
            proof['miss']+=1
        else:proof[v[2]]+=1
    ok=not proof['miss']
    print('PASS'if ok else 'FAIL',n,n,4,4,4,j,boxes,count,round(perf_counter()-start,3),dict(proof),path,flush=True)
    assert ok
if __name__=='__main__':
    verify(sys.argv[1])
