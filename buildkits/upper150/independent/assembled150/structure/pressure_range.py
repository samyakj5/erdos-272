"""Generate the box inputs needed for the short-avoider pressure argument."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from pressure_rows import generate
if not __debug__:raise RuntimeError()
def cap(n):
 for b,h in [(159,32),(169,30),(179,26),(199,25),(209,23),(219,22)]:
    if n<=b:return h
 raise ValueError()
if __name__=='__main__':
 n0,n1,h0,step=map(int,sys.argv[1:])
 assert 150<=n0<=n1<=219
 for n in range(n0,n1+1):
    for h in range(h0,cap(n)):
        generate(n,h,step)
