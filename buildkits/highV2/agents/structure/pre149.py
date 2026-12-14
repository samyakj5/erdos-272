"""Second threshold >=12 and largest threshold >=31 on boards 120..149."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from age import *
from boost import boost
from strong import Q,second,budget
Q[12]=78
def improved(n,h):
    N=n-1
    S=bnd(n,2)-2
    J=goal(n)-M(n)-comb(N,2)+comb(N-h,2)
    L=max(n-1,boost(n,h))
    q=min(triple(2)[h][2],comb(h-1,2)-(h-1)//2)
    assert q>=S
    D=m(n)
    while D>=0:
        A=m(n)-D
        E=medium.surcharge(n,h,A,q)
        B=budget(n,D)+E
        if medium.uncovered(n,A)+E<q*(L+1):return True
        new=min(B//q,(B-(q-S)*(L+1))//S)-J-1
        if new>=D:return False
        D=new
    return True
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Run with assertions enabled.')
 total=0
 for n in range(120,150):
    assert second(n,12,78),n
    for h in range(31,n//2+2):
        assert improved(n,h),(n,h)
        total+=1
 print('Passed',30,'second threshold tests and', total,'first threshold tests')
