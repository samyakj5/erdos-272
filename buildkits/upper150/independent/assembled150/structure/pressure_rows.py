"""Generate numerical requests for pressure.go using the earlier medium bounds."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/"pairs"))
from below import (prices,Q,goal,M,m,bnd,extra,oldextra,budget,lower,medium)
from math import comb
from functools import cache
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
@cache
def datum(n,h):
    q=Q[h] if h in Q else prices(h)[0]
    s=bnd(n,2)-2
    J=goal(n)-M(n)-comb(n-1,2)+comb(n-1-h,2)
    L=max(n-1,lower(n,h))
    assert q>=s>0
    return q,s,J,L
def target(n,h,d,D):
    q,s,J,L=datum(n,h)
    fee=(extra if h in Q else oldextra)(n,h,D,q)
    B=budget(n,D)+fee
    if medium.uncovered(n,m(n)-D)+fee<q*(L+1):
        return 0,0
    return B-q*(J+d+1)+1,B-(q-s)*(L+1)-s*(J+d+1)+1

def generate(n,h,step,lo=0,hi=None):
    if hi is None:hi=m(n)
    q,s,J,L=datum(n,h)
    print('start',n,h,q,s,lo,hi)
    for d in range(lo,hi+1,step):
        D=min(hi,d+step-1)
        a,b=target(n,h,d,D)
        if min(a,b)>0:
            print('box',d,D,a,b)
    print('end',flush=True)
if __name__=='__main__':
    n0,n1,h0,h1,step=map(int,sys.argv[1:])
    for n in range(n0,n1+1):
        for h in range(h0,h1+1):
            generate(n,h,step)
