"""Two base cases and the extension-position calculation from four.tex."""
from pathlib import Path
import sys
from math import gcd
sys.path.insert(0,str(Path(__file__).resolve().parent))
from upper import shapes
if not __debug__:raise RuntimeError('assertions required')
if __name__=='__main__':
    for first,b in ((10,1),(11,2)):
        bad=shapes(first,b)
        assert not bad
        low=min(sum(u-gcd(i,u)>=m for i in range(1,m))
                for m in range(first,68)for u in range(m+1,69))
        assert low>b
        print('root',first,b,len(bad),low)
