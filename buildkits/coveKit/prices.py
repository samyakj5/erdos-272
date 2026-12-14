"""Verify the minimum-size pair correction and generate all small clipped prices."""
from collections import Counter
from pathlib import Path
import re
import sys

ROOT=Path(__file__).resolve().parent
sys.path.insert(0,str(ROOT))
from count import proof, orders, ideals, coarse
from regular import EPS, regular, target


def prices(n,t):
    total=0
    out=Counter()
    for g in range(1,n):
        for D in ideals(orders(g)):
            total+=1
            for k,v in coarse(n,g,D,t).items():
                out[g,k]=max(out[g,k],v)
    return total,out


def large():
    total,table=prices(299,1)
    actual={k:max(table[g,k] for g in range(1,299)) for k in range(3,300)}
    assert total==4463
    assert all(v==int(4<=k<=28) for k,v in actual.items())
    print("299 positions",total,"divisor lists, unit correction exactly for 4..28")


def small():
    rows=[]
    for n in range(22,52):
        _,table=prices(n,2)
        for (g,k),v in sorted(table.items()):
            if 4<=k<=n//2+1 and v:
                rows.append(f'tax2[{n}][{g}][{k}]={v}')
    src=(ROOT/'cove'/'corrections.go').read_text()
    actual=re.sub(r'\s+','',src)
    assert actual=='packagemainfuncinit(){'+''.join(rows)+'}'
    print("Verified",len(rows),"nonzero corrections on the small boards")


def main():
    proof()
    large()
    small()
    # Cross-check the exact epsilon values consumed by the graph tests.
    src=(ROOT/'cove'/'board.go').read_text()
    listing=src.split('var missed = [X][X]int{',1)[1].split('\n}',1)[0]
    charges={int(n):{int(k):int(v) for k,v in re.findall(r'(\d+):\s*(\d+)',row)}
             for n,row in re.findall(r'(\d+):\s*\{([^}]+)\}',listing)}
    assert charges==EPS
    assert all(regular(n)+7*n-25<=target(n) for n in range(94,300))
    print("Verified the graph lower-bound table and the elementary estimate for h=k=3")


if __name__=='__main__':
    main()

