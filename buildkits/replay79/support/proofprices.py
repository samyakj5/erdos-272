"""Regenerate the three fee tables used by the 60 to 79 comparisons."""
from pathlib import Path
import sys
if not __debug__:raise RuntimeError('Assertions required')
sys.path.insert(0,str(Path(__file__).resolve().parent))
from figaudit import books
from fabric2 import pack,bag
from figprice import LOW,BOOK,P1,P2
assert P1[5:]==(6,10,15,21,28) and P2[5:]==(7,14,21,32,42)
assert books()==LOW
assert pack(bag(7,9))==BOOK[7]
print('Verified the exceptional allowances at 5, 6 and 7.')
