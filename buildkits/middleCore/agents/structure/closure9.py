"""Exceptions to 48 private triples on 9-element sets of core 5 or 6."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from exact5 import lines,combinations,cache,Counter,shapes,patterns
from math import gcd
D=60**5

def count9(W):
    v=[0,0,0,0,0]
    for a,b in combinations(sorted(W),2):
        d=b-a
        for i in range(2,7):
            if a+i*d not in W:break
            v[i-2]+=1
    return v
def check(L):
    P=frozenset(i*D for i in range(1,L+1))
    z=Counter();ev=[]
    @cache
    def extend(W):
        r=9-len(W);z[r]+=1
        a,b,c,d,h=count9(W)
        if h or (L==5 and d):return
        long=b+c+2*d
        if r==0:
            q=84-a-2*long
            if q<48:
                assert all((2*t)%D==0 for t in W-P)
                ev.append((q,tuple(sorted(2*t//D for t in W-P))))
            return
        more={1:0,2:0,3:2,4:6}[r]
        if long+more>10:
            # no available longer crossing line. allow all-candidate 3-term completions.
            assert r<=2,(L,r,a,b,c,d)
            if r<=2:
                assert a+(3 if r==2 else 0)+2*long<=36,(L,r,a,b,c,d,sorted(W))
                for T in set(lines(W,3)):
                    if not T<=W:extend(W|T)
        for i in range(4,L+1):
            for T in set(lines(W,i)):
                if not T<=W and len(W|T)<=9:extend(W|T)
    extend(P)
    assert sorted(ev)==([] if L==5 else [
        (44,(-10,-6,-2)),(44,(1,3,5)),(44,(9,11,13)),(44,(16,20,24)),
        (47,(-8,-2,16)),(47,(-2,5,7)),(47,(-2,16,22)),(47,(7,9,16))])
    print(L,z,len(ev),sorted(ev))
if __name__=='__main__':
    assert __debug__
    assert max(sum(patterns(U).values())for U in shapes(4))<=6
    check(5);check(6)
