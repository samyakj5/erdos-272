"""Run the same exact verifier with a queue that records every unresolved singleton."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
import balcony122 as d
from lower import Geo
from verify_lower import split_box
from dataclasses import replace
from collections import Counter
from time import perf_counter

def leaves(B,maxboxes=60000):
    spare=B.budget4();N=B.N;M=B.M
    assert M==N
    start=perf_counter()
    stats=Counter()
    if B.cost(1)*4<=spare:return stats,None
    pending=[Geo((M+1)**2)]
    while pending:
        G=pending.pop().tighten(N,M)
        if G is None:continue
        stats['boxes']+=1
        if stats['boxes']%500==0:print('running',N,stats['boxes'],G,round(perf_counter()-start,2),flush=True)
        need=G.minimum(N)
        allowed=(need+spare)//4
        coarse=(G.lo+G.lz+G.le+G.la==0 and G.hi==M and G.D>(M*M)//3)
        for level in ((0,2)if coarse else (2,)):
            bound=d.verifier.estimate(B,G,8,level,refined=True,early=allowed)
            req=4*bound[0]-spare
            if req<=need:
                stats[bound[2]]+=1;break
            if req<=G.D-max(1,(G.D-need)//30):
                stats['descent']+=1
                pending.append(replace(G,D=req-1));break
        else:
            if stats['boxes']>=maxboxes:return stats,(G,req,bound)
            new=split_box(G,N,M,spare)
            if not new:
                assert G.lo==G.hi and G.lz==G.hz and G.le==G.he and G.la==G.ha
                assert need==G.D
                print('leaf',N,G.lo,G.lz,G.le,G.la,3 if B.pair else B.branch,req,bound,flush=True)
                stats['unresolved']+=1
                if stats['unresolved']>=80:return stats,(G,req,bound)
                continue
            if req<=G.D:new=[replace(g,D=req-1)for g in new]
            stats['split']+=1
            pending.extend(new)
    return stats,(('leaves',stats['unresolved'])if stats['unresolved']else None)

if __name__=='__main__':
    assert __debug__
    n,k,*p=[int(x)for x in sys.argv if x.isdigit()]
    assert 42<=n<=69 and k==4
    if n<60:d.flank.stepcosts=d.steps42
    for case in p:
        h,j=divmod(case,10)
        assert h==4 and 1<=j<=3
        B=d.march.Slender(n,n,k,k,h,h,False,min(2,j),j==3)
        d.verifier.estimate=d.gates
        start=perf_counter()
        s,f=leaves(B)
        if f is None:print('PASS',n,n,k,h,h,j,s['boxes'],round(perf_counter()-start,3),dict(s),flush=True)
        else:print('FAIL',n,k,h,j,s['boxes'],f,round(perf_counter()-start,3),dict(s),flush=True)
