"""Independent check of the intermediate-board budgets and the high-board index."""
import ast
from collections import Counter
from functools import cache
from itertools import product
from pathlib import Path
from math import comb
if not __debug__:raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent

@cache
def grids(n,L):
    total=0
    for step in range(2,(n-1)//(L-1)+1):
        size=len(range(0,n,step))
        center=size//2
        total+=sum(y-x>=L-1 for x in range(center+1)for y in range(center,size))
    return total

@cache
def short(n,k):
    # Two symmetric positions separated by g/d on a maximal grid.
    gain=Counter()
    for step in range(2,(n-1)//2+1):
        size=len(range(0,n,step))
        for separation in range(1,min(size,k-1)):
            u=(size-1-separation)//2
            v=u+separation
            for i in range(3,k):
                count=sum(x<=u and x+i>v for x in range(size+1-i))
                gain[step*separation]+=count
    return n-1+max(gain.values())

def allowance(n,k,h,j):
    if j==1:return short(n,k)
    if j==3:return n
    if h==k:return min(n,k*(k-1)+1)
    return min(h,(n-1)//(k-1))

def audit(log):
    wanted={(n,k,h,j)for n in range(150,200) for k in (5,6)for h in range(k,12)for j in (1,2,3)}
    boxes=Counter()
    for row in log:
        if not row.startswith('PASS '):continue
        _,N,K,H,J,A,summary=row.split(' ',6)
        n,k,h,j,a=map(int,[N,K,H,J,A])
        wanted.remove((n,k,h,j))
        stats=ast.literal_eval(summary)
        assert all(isinstance(v,int) and v>=0 for v in stats.values())
        assert stats['boxes']>0 and sum(stats.values())==2*stats['boxes']
        boxes[n]+=stats['boxes']
        base=comb(n,2)+(n+3)//4-allowance(n,k,h,j)-grids(n,k+(j>1))
        assert a==4*(base-(n+1)**2//4)-1,(n,k,h,j)
    assert not wanted and sum(boxes.values())==9294
    assert [sum(boxes[n]for n in range(i,i+10))for i in range(150,200,10)]==[2755,2075,1711,1456,1297]
    assert [r for r in log if r.startswith('Board ')]==[f'Board {i} 39 {boxes[i]}'for i in range(150,200)]
    assert log[-1]=='Verified 1950 choices using 9294 boxes'
    print('PASS 1950 distinct indexed alternatives, reconstructed all targets over 9294 boxes')

def partition():
    def above(n):
        return next(c for a,c in [(69,11),(149,11),(209,12),(257,13),(299,16)] if n<=a)
    def old(n,k,h):
        return k>=7 or k>=5 and h>=12 or (n>=70 or k>=5) and h>=above(n)
    extra={(n,k,h)for n in range(150,300)for k in (4,5,6) if k!=4 or n<=181 for h in range(k,12)}
    assert len(extra)==2206 and all(not old(*t)for t in extra)
    total=sum(old(n,k,h)for n in range(22,300)for h in range(4,n//2+2)for k in range(4,h+1))
    assert total==1073990 and total+len(extra)==1076196
    print('PASS index union',total,'+',len(extra),'=',total+len(extra))
if __name__=='__main__':
    audit((here/'highwindow.log').read_text().splitlines())
    partition()
