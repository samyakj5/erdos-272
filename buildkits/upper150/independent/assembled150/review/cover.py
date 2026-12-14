"""Independent check of board/k/h/branch coverage for the supplemental bands."""
from collections import Counter
from itertools import product
from pathlib import Path
import re,sys
if not __debug__:raise RuntimeError("Assertions required")
pattern=re.compile(r'Joint\(N=(\d+), M=(\d+), K=(\d+), U=(\d+), H=(\d+), V=(\d+), through=False, branch=([12])\) (\d+) None [\d.]+')
def inspect(lines):
    covered=Counter();sub=0;pair=None
    for s in lines:
        parts=s.split()
        if parts[0]=='Trial':
            assert parts[4:6]==['0','failures'] and len(parts)==7
            assert (int(parts[1]),int(parts[2]))==pair and sub==int(parts[3]) and sub>0
            return covered,sub
        m=pattern.fullmatch(s)
        assert m,s
        n,N,k,K,h,H,r,z=map(int,m.groups())
        assert n<=N and k==K and k<=h<=H and z>=0
        assert pair is None or pair==(n,N)
        pair=(n,N)
        covered.update(product(range(n,N+1),[k],range(h,H+1),[r]))
        sub+=z
    raise ValueError('Incomplete log')
def verify(first,last,filenames):
    count=Counter()
    total=0
    for f in filenames:
        ls=Path(f).read_text().splitlines()
        if ls[-1].startswith('Checked '):
            v=ls.pop().split()
            assert v[0]=='Checked' and v[1] in ('prior','narrow')
            a,b,c,d,h,s=map(int,v[2:])
            assert 210<=a<=b<=279 and 6<=c<=d<=14 and h==15
            covered,sub=inspect(ls)
            assert s==sub and covered==Counter((n,k,j,r) for n in range(a,b+1) for k in range(c,d+1) for j in range(k,16) for r in (1,2))
        else:covered,sub=inspect(ls)
        assert ls[-1].startswith('Trial ') and sum(s.startswith('Trial ') for s in ls)==1
        count.update(covered)
        total+=sub
    target=Counter((n,k,h,r) for n in range(first,last+1) for k in range(6,14+(n>=245)) for h in range(k,16) for r in [1,2])
    assert count==target,(list((target-count).items())[:5],list((count-target).items())[:5])
    print('Passed',first,last,len(count),'board/k/h/branch choices',total,'boxes',len(filenames),'trials')
if __name__=='__main__':verify(int(sys.argv[1]),int(sys.argv[2]),sys.argv[3:])
