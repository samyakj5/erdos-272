import sys
from pathlib import Path
sys.path.insert(1,str(Path(__file__).resolve().parents[4]/'agents'/'structure'))
import fern70 as f, railing113 as railing108,railing103,slots111
railing103.slots103=slots111
import weight104a,weight104b
railing103.weight92=weight104a;railing103.weight100=weight104b
prior=f.gates
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    v=prior(B,G,limit,level,refined,dbg,early)
    n,h=B.N,B.H
    goal=(B.budget4()+G.minimum(n))//4
    if not level or v[0]<=goal or G.lo!=G.hi or G.hz-G.lz>32 or G.he-G.le>32 or B.K!=4 or h<=4:return v
    X=f.Geometry(B,G,level)
    if B.branch==1:
        rawcost=f.star(n,1,h)+f.star(n-1,1,3)+n-4
        bonus=f.gain(B)-1 if rawcost<=goal+f.dart3.loss(n,4,h) else 0
        if railing108.apply(B,G,X,goal,dbg,bonus):return goal,0,'railing113'
    if B.branch==2 and railing103.apply(B,G,X,goal,dbg):return goal,0,'railing103'
    return v
if __name__=='__main__':
 f.gates=f.step16.gates=gates
 n,k,*p=[int(v)for v in sys.argv if v.isdigit()]
 assert 60<=n<=69 and k==4 and p and all(5<=x//10<=10 for x in p)
 f.sweep(n,k,p)


