"""Supplementary verification of k=5,6 via the intermediate-board estimates."""
from pathlib import Path
from functools import cache
import sys
if not __debug__: raise RuntimeError('Assertions required')
here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parents[3]/'agents/algebra/check42'))
from low80 import formula,shortfirst
args=list(map(int,sys.argv[1:]))
sys.argv=['verify','--simple','--gap']
import window80,group80,depth80,clear80,small_center
from window80 import march,verifier
assert small_center.MAX>=199
@cache
def rates(n,L,t):
    assert 150<=n<=199 and 5<=L<=11 and t in (1,2)
    row=tuple(clear80.star(n,t,r)for r in range(12))
    assert row[0]==0 and min(y-x for x,y in zip(row,row[1:]))>12
    return row
for module in (window80,group80,depth80,clear80):module.rates=rates
class Direct(march.Slender):
    @cache
    def budget4(self):
        assert self.N==self.M and self.K==self.U and self.H==self.V and not self.through
        return formula(self.N,self.K,self.H,3 if self.pair else self.branch)
    def cost(self,t):
        assert t==1
        return self.N**3
verifier.estimate=window80.gates

def board(n):
    assert 150<=n<=199
    boxes=0
    for k in (5,6):
        for h in range(k,12):
            for j in (1,2,3):
                B=Direct(n,n,k,k,h,h,False,min(j,2),j==3)
                assert B.lower()==k+int(j!=1)
                if j==1:assert window80.gain(B)==shortfirst(n,k)
                stats,fail=verifier.prove(B,maxboxes=10000)
                assert fail is None,(n,k,h,j,stats,fail)
                assert stats['boxes']>0
                print('PASS',n,k,h,j,B.budget4(),dict(stats))
                boxes+=stats['boxes']
    print('Board',n,39,boxes)
    return boxes
if __name__=='__main__':
    if args:assert all(150<=n<=199 for n in args)
    else:args=range(150,200)
    total=sum(board(n)for n in args)
    print('Verified',len(args)*39,'choices using',total,'boxes')
