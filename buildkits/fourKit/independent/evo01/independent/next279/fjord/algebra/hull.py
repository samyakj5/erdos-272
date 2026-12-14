"""Charge the uncovered edges inside each row against its internal fringe."""
from joint290 import *

def gate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    X=Geometry(B,G,level)
    k=B.lower();M=B.M
    best=(B.cost(1),1,'fixed')
    w=0
    for t in range(1,min((k-2)//3+1,limit)+1):
        if t>1:w+=(2*t-1)*X.near(t-1)
        cap=star(M,t,B.U)
        high=star(M,t,B.V)
        exterior=G.hi*cap+(high-cap if G.hi else 0)
        graph=G.hz*star(M,t,1)//(k-1-t)
        m=(exterior+graph+w)//(t*t)
        best=min(best,(m,t,'hull'))
        if dbg:print('hull',t,m,w,exterior,graph)
        if early is not None and best[0]<=early:return best
    return best

def hull(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    val=joint(B,G,limit,level,refined,dbg,early)
    if (early is not None and val[0]<=early):return val
    return min(val,gate(B,G,limit,level,refined,dbg,early))

verifier.estimate=hull
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        from ferrers import failures
        for B,G in failures():
            print(B,(B.budget4()+G.minimum(B.N))//4,gate(B,G,dbg=True),flush=True)
