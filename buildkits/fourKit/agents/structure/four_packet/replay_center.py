"""Replay exactly the assigned k=4 placements, using the original C++ code."""
from pathlib import Path
import csv,sys
here=Path(__file__).resolve().parent
base=here.parents[1]/'pairs/gap22/quad'

def indices(name,n,h):
    out=set()
    with (here/'pivots.tsv').open(newline='')as f:
        for z in csv.DictReader(f,delimiter='\t'):
            if (z['driver'],int(z['n']),int(z['h']))!=(name,n,h):continue
            c=int(z['c'])
            for p in range(int(z['from']),int(z['to'])+1):
                assert 0<=2*c<n and 0<=p<n and (c,p) not in out
                out.add((c,p))
    assert out
    return sorted(out)
def main(name,n,h,first=0,last=99):
    assert 22<=n<=52 and 4<=h<=10 and name.isalnum() and name.isascii()
    jobs=[(c,p)for c,p in indices(name,n,h) if first<=c<=last]
    assert jobs
    sys.path.insert(0,str(base/name))
    import check
    checked=nodes=0
    for c,p in jobs:
        t,k,w=check.task(n,h,c,p)
        if t!=1:raise RuntimeError((name,n,h,c,p,t,k,w))
        assert 0<=k<=1000000  # direct inequality may finish before recursion
        print('CELL',name,n,h,c,p,t,k)
        checked+=1;nodes+=k
    print('CENTERS',name,n,h,'PASS',checked,nodes)
if __name__=='__main__':
    if not __debug__:raise RuntimeError('enable assertions')
    main(sys.argv[1],int(sys.argv[2]),int(sys.argv[3]),*map(int,sys.argv[4:]))
