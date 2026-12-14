import sys
from pathlib import Path
ag=Path(__file__).resolve().parents[4]/'agents'
sys.path.insert(1,str(ag/'structure'))
sys.path.extend([str(ag/'algebra'),str(ag/'algebra'/'check60')])
import fern72 as parent
import fern70 as f
from fern70 import *
import tidecluster6 as tm,anchorage6
assert tm.native==anchorage6.native
pre=f.gates
def test(B,G,goal,dbg=False):
    n=B.N;h=B.H
    if h<6 or G.lo!=G.hi or G.hi>60:return False
    U=Improved(n,n,4,4,h,h,True)
    Y=Geometry(U,G,2)
    if min(Y.A,Y.T)<1 or Y.A+Y.T+G.hi!=n+1:return False
    if B.branch==1:
        loss=dart3.loss(n,4,h)
        if star(n,1,h)+star(n-1,1,3)-2>goal+loss:return False
        cases=[(7,4,gain(B),1),(6,4,gain(B)-1,2)]
    else:cases=[(7,4,n-2*h,3)] if B.pair else [(9,5,0,4)]
    F2=price(n,2,h)
    Q=((n+1)**2-G.minimum(n))//4
    bound=None
    for Yoff,H,bonus,choice in cases:
        L=B.lower();q=goal+bonus
        F0=tuple(price(n,1,H)[:h+1])
        cap2=bands51(B,2)if choice!=2 else 2*F2[3]-9
        ceiling=2*(q+1)-1-cap2
        fee=mg66.net(n,L,h,2,F0,tuple(F2),Yoff,Q)
        if fee>ceiling:return False
        if bound is None:
            bound=min(Y.near(1),tm.cap(Y,min(7,h-1),h,min(h,7)))
        if dbg: print('tier',n,h,choice,L,bonus,Yoff,cap2,fee,bound,ceiling-fee,flush=True)
        if fee+bound>ceiling:return False
    return True
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    v=pre(B,G,limit,level,refined,dbg,early)
    n,h=B.N,B.H
    goal=(B.budget4()+G.minimum(n))//4
    if not level or v[0]<=goal or G.lo!=G.hi or G.hz-G.lz>32 or G.he-G.le>32 or B.K!=4 or h<=4:return v
    if test(B,G,goal,dbg):return goal,0,'tier'
    X=Geometry(B,G,level)
    if B.branch==1:
        rawcost=star(n,1,h)+star(n-1,1,3)-2
        bonus=gain(B)-1 if rawcost<=goal+dart3.loss(n,4,h) else 0
        if parent.railing108.apply(B,G,X,goal,dbg,bonus):return goal,0,'railing113'
    if B.branch==2 and parent.railing103.apply(B,G,X,goal,dbg):return goal,0,'railing103'
    return v
if __name__=='__main__':
 f.gates=f.step16.gates=gates
 n,k,*p=[int(v)for v in sys.argv if v.isdigit()]
 assert 60<=n<=69 and k==4 and p and all(5<=x//10<=10 for x in p)
 f.sweep(n,k,p)

