"""Inject the short members into positions in addition to a constant.
Only the short member credit in the first witness alternative changes.
"""
from cape80 import *
import cape80, port80
from functools import lru_cache
prior=port80.plans
@lru_cache(maxsize=500)
def stronger(B):
    n,k,h=B.N,B.K,B.H
    assert n==B.M and 60<=n<=79 and k in (5,6) and h==B.V and B.branch==1 and not B.pair
    P=gain(B)
    out=[]
    for i,(rows,credit) in enumerate(prior(B)):
        if i!=1:
            out.append((rows,credit))
            continue
        revised=[]
        for u,v,j,used,b in rows:
            if (u,v)==(k-2,k):
                short=n+(7 if k==6 else 2)
            else:
                assert (u,v)==(k-1,k-1)
                short=n-2
            # Both are absolute savings against P. Use only the larger.
            revised.append((u,v,j,max(used,P-short),b))
        item=min(row[3] for row in revised)
        assert item>=credit and item>=0 and item<=P and len(rows)==len(revised)
        out.append((tuple(revised),item))
    return tuple(out)
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    assert port80.plans is prior
    try:
        port80.plans=stronger
        return cape80.gates(B,G,limit,level,refined,dbg,early)
    finally:
        port80.plans=prior

