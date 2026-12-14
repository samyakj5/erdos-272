"""Comparison of the mixed 7,8 witness costs with the alternative envelope."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from arch2 import *
if not __debug__:raise RuntimeError('Keep Python assertions enabled.')
for n in range(80,120):
    for t in range(1,4):
        assert all(two(n,t,7,8,j,9)<=light9(n,t)for j in range(1,6))
        costs=[star(n,t,j)-j*(n-2)+comb(j,2)for j in range(10)]
        assert costs==sorted(costs)
        assert gain(Thin(n,n,9,9,9,9,False,1,False))>=n-2+regularshort(n,6)
print('Mixed witness comparison and first-hit monotonicity passed on 80..119.')
