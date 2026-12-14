"""Additional common-pair thresholds on 37, 48 and 59 positions.

Run with python3 -IB endpoints.py. Use the same check42 directory as
penthouse5.py. The script may also be placed directly in that directory.
The existing exceptional tables are verified in the Portico calculation.
"""
from math import comb
from pathlib import Path
import sys
here = Path(__file__).resolve().parent
if (here/'penthouse5.py').is_file():
    check42 = here
else:
    check42 = here.parents[2]/'check33/mid56/agents/algebra/check42'
sys.path.insert(0, str(check42))
from penthouse5 import net, overlaps, price, EXACT, rfee, bill6, crt6

def ap_cap(n, c, p):
    if (n, c, p) != (48, 10, 25):
        return 20
    # If c has index i in a progression of length m and p>c lies
    # in its hull, i*p <= c*(m-1). Count possible indices of d.
    indices = [(m, i) for m in range(2, 6) for i in range(m)
               if i*p <= c*(m-1)]
    left = sum(i for m, i in indices)
    right = sum(m-1-i for m, i in indices)
    assert (left, right) == (2, 15)
    return max(left, right)

def verify(n, h):
    q = comb(h-1, 2)
    t = q-10
    W = rfee(h, q, t)
    B = comb(n, 2)+(n+3)//4
    budget = 4*(q*(B+1)-net(n)-overlaps(n)-price(n, EXACT[h]))
    reserve = (3*q+6)*(n+7)+20*(q-6)
    cells = []
    for c in range((n+1)//2):
        D = comb(n-1, 2)-c//2-(n-1-c)//2-min(c, n-1-c)
        room = budget-t*D-sum(W(c//g, (n-1-c)//g) for g in range(1, n))
        for p in range(n):
            initial = room-bill6(n, h, q, t, c, p)-reserve
            margin = initial
            if margin <= 0:
                margin = max(margin, room-crt6(n, h, q, t, c, p)-reserve)
            saving = (20-ap_cap(n, c, p))*(q-6)
            if saving:
                assert (n, h, c, p, initial, margin, saving) == (48, 8, 10, 25, -864, -61, 75)
                print('correction', n, h, c, p, 'margin', margin, 'saving', saving, 'final', margin+saving)
            margin += saving
            assert margin > 0, (n, h, c, p, margin)
            cells.append((margin, c, p, initial <= 0))
    result = reserve, len(cells), sum(x[3] for x in cells), min(cells)[:3]
    assert len(cells) == ((n+1)//2)*n
    if n == 37:
        center = [x for x in cells if x[2] == 18]
        assert (len(center), sum(x[3] for x in center), min(center)[:2]) == (19, 12, (50, 5))
    return result

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions.')
    for n, h, expected in [(37, 7, (2424, 703, 56, (1, 2, 16))),
                           (48, 8, (4095, 1152, 136, (2, 5, 27))),
                           (59, 9, (6380, 1770, 44, (38, 10, 32)))]:
        output = verify(n, h)
        assert output == expected, (n, h, output)
        print('PASS', n, h, 'reserve, cells, simultaneous, (min, c, p)', output)
