"""Threshold lift for unsplit nontrivial overlaps. Use only in alternative 1, h=k."""
from support80 import *
import support80,port80,cape80
from low80 import target4
from functools import lru_cache
@lru_cache(maxsize=500)
def chosen(B):
    p=support80.stronger(B)
    k=B.K
    rows,cr=p[0]
    targets=tuple(row for row in rows if not (row[0]==row[1]==k and row[2]==k-1 and row[4]==k-2))
    assert len(rows)==len(targets)+1
    return ((targets,cr),*p[1:])

class Raised(march.Slender):
    def budget4(self):
        assert self.N==self.M and self.K==self.U==self.H==self.V and self.branch==2 and not self.pair
        k=self.K
        # Compress points with identical incidence on the k-members.
        # An overlap has j>=2, so at most k+(k-2)^2 rows.
        assert k==6
        U=21
        return target4(self.N,k,k,2,'cape')+4*(1+k*(k-1)-U)
@lru_cache(maxsize=1000)
def groups_raise(B):
    k=B.K
    assert isinstance(B,Raised) and B.lower()==k+1
    return ((tuple((k,k,j,0,0)for j in range(2,k-1)),0),)
@lru_cache(maxsize=1000)
def other(B):
    p=chosen(B)
    assert len(p)==3 and p[-1][0]==tuple((B.K,B.K,j,gain(B),0)for j in range(2,B.K-1))
    return p[:2]
@lru_cache(maxsize=500)
def lifted(B):
    n=B.N;k=B.K
    return Raised(n,n,k,k,k,k,False,2,False)
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    assert B.branch==1 and B.H==B.K and B.K in (5,6) and not B.pair
    f=(limit,level,refined,dbg,early)
    before=port80.plans
    try:
        port80.plans=chosen
        base=cape80.gates(B,G,*f)
    finally:port80.plans=before
    q=(B.budget4()+G.minimum(B.N))//4
    if base[0]<=q and not dbg:return base
    old=port80.plans
    try:
        port80.plans=other
        sh=cape80.gates(B,G,*f)
        if sh[0]>=base[0] and not dbg:return base
        Y=lifted(B)
        delta=B.budget4()-Y.budget4()
        assert delta%4==0
        port80.plans=groups_raise
        high=cape80.gates(Y,G,*f)
        ans=min(base,(max(sh[0],high[0]+delta//4),0,'lift'))
        if dbg:print('LIFT',base,sh,high,delta//4,ans)
        return ans
    finally:port80.plans=old
