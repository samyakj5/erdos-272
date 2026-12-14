"""Verify the high-rate table and the local half-grid extensions."""
import sys
from pathlib import Path
from math import comb
if not __debug__:raise RuntimeError("Assertions required")
base=Path(sys.argv[1] if len(sys.argv)>1 else ".").resolve()
sys.path.insert(0,str(base/"pairs"))
import strong, tworoot
strong.verify_prices()
table=(170,196,204,249,265,315,337,378,406,466,490,498,510,570,603,660,690,789,789,879,927,984,1029,1113,1131)
for k,q in enumerate(table,16):
    assert q == (strong.Q[k] if k<=17 else tworoot.prices(k)[0])
    assert comb(k-1,2)-(k-1)//2 <= q <= 2*comb(k-2,2)-2
    if k<=17:
        strong.strongcharges(k)
    else:
        assert strong.rates()[k]>=q
        tworoot.charges(k)
    print(k,q)
