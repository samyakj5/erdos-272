"""Descending ordinary deficits on n=210..299. No searches over geometric shapes.

Call python3 -IB short.py PATH with PATH containing pairs/ and structure/.
Uses the maximum J_2=7 from the companion fee.py check at board size 299.
"""
from math import comb
from functools import lru_cache
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Assertions must be enabled")
base=Path(sys.argv[1] if len(sys.argv)>1 else ".").resolve()
sys.path[:0]=[str(base/"pairs"),str(base/"structure")]
import strong, below, tworoot
from crosscuts import slots

def verify(n,h):
    prices = strong if h in strong.Q else tworoot
    q = strong.Q[h] if h in strong.Q else tworoot.prices(h)[0]
    L = max(n,below.lower(n,h)+1)
    R = comb(n-1,2)-comb(n-1-h,2)
    J = strong.goal(n)-strong.M(n)-R
    s = strong.bnd(n,2)-2
    lam = q-comb(h-1,2)+(h-1)//2
    assert q>=s and lam>=0

    @lru_cache(None)
    def data(D):
        W = slots(n,h,D)
        E = prices.charges12(n,h,D)+lam*W
        if below.medium.uncovered(n,strong.m(n)-D)+E<q*L:
            return None
        return W,tworoot.budget(n,D)+E

    visits = 0
    for k in range(4,14): # k=13 represents all second minima at least 13
        r = tworoot.triple(1)[k][1]
        assert 0<=r<s
        rates = [(v,strong.loss(n,v,k)) for v in (q,s)]
        D = strong.m(n)
        while D>=0:
            visits += 1
            outputs = data(D)
            if outputs is None:
                break
            W,B = outputs
            new = min((B-(q-v)*L-r*(R-n+2)-rho)//v for v,rho in rates)-J-1
            if k<13:
                raw = (k-1)**2*(n-k-1)
                U = min(raw,(raw+7*(k-1)**2+W)//2)
                if U<L:
                    break
                new = min(new,U-J-1-max((rho+v-1)//v for v,rho in rates))
            assert new<D,(n,h,k,D,new)
            D = new
    return visits

if __name__=="__main__":
    total = steps = 0
    for a,b,top in [(210,219,22),(220,226,21),(227,247,20),(248,299,19)]:
        results = [verify(n,h) for n in range(a,b+1) for h in range(16,top)]
        print(a,b,top-1,len(results),10*len(results),sum(results),flush=True)
        total += len(results)
        steps += sum(results)
    assert total==335
    print("passed",total,10*total,steps)
