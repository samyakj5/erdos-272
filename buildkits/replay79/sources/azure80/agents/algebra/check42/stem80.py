"""Separate estimates with the correct short-row count in each individual case."""
from petal80 import *
import petal80,port80,cape80
from functools import lru_cache
@lru_cache(500)
def bands(B):
    P=gain(B);k=B.K
    p=chosen(B)
    small=p[0]
    out=[(tuple(r for r in small[0] if r[3]==cr),cr) for cr in (P-1,P)]
    assert sum(len(r) for r,_ in out)==len(small[0]) and all(r for r,_ in out)
    for key in (0,1,2):
        rows=tuple(item for item in p[1][0]
                   if (0 if item[0]==k-2 else 1 if item[3]<P-k else 2)==key)
        assert rows
        out.append((rows,min(row[3] for row in rows)))
    assert len(p[1][0])==sum(len(x[0])for x in out[2:])
    return tuple(out)
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    assert B.branch==1 and B.H==B.K==6 and not B.pair
    f=(limit,level,refined,dbg,early)
    base=petal80.gates(B,G,*f)
    q=(B.budget4()+G.minimum(B.N))//4
    if base[0]<=q and not dbg:return base
    old=port80.plans
    try:
        port80.plans=bands
        sh=cape80.gates(B,G,*f)
        if sh[0]>=base[0] and not dbg:return base
        Y=lifted(B)
        delta=B.budget4()-Y.budget4()
        assert delta%4==0
        port80.plans=groups_raise
        high=cape80.gates(Y,G,*f)
        ans=min(base,(max(sh[0],high[0]+delta//4),0,'band'))
        if dbg:print('BAND',base,sh,high,delta//4,ans)
        return ans
    finally:port80.plans=old
