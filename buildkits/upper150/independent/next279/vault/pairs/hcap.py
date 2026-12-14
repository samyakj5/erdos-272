"""Additional upper cap for the ordinary-interval deficit in a geometric box."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from functools import lru_cache
from math import comb
import strong as S
from tworoot import virtual,pool,missing,width,triple,charges,local

charges12=lru_cache(60000)(S.charges12)

@lru_cache(2000)
def band(N,M,k,j,h):
    q=S.Q[j]
    assert 2<=k<=j<=h<=N-2
    p=min(q,triple(2)[k][2],comb(k-1,2)-(k-1)//2)
    if k<12:p=triple(1)[max(3,k)][1]
    assert 0<=p<=q
    base=min(q*(S.goal(n)-S.M(n)-n+2)+S.loss(n,q,k) for n in range(N,M+1))
    cut=min(virtual(n) for n in range(N,M+1))
    R=comb(M-1,2)-comb(M-1-h,2)-(M-2)
    return q,base-(q-p)*R,cut

@lru_cache(60000)
def localfee(M,D,k):
    if k<12:return 0
    return sum(local(M,D,d,k-1,charges(k)[0],True) for d in range(1,(M-1)//k+1))

def hcap(N,M,k,j,h,G,W1=None):
    """Necessary upper cap for (n+1)^2 - 4 A1. Assumes second threshold >= k and first in [j,h]."""
    assert 150<=N<=M<=700 and j in S.Q
    q,base,cut=band(N,M,k,j,h)
    A=max(0,S.m(N)-(G.D//4-3))
    if A>S.m(M):return -1
    D=S.m(M)-A
    lo=max(0,width(A),N-G.hi)
    hi=M-G.lo
    if lo>hi:return -1
    t=max(-comb(w,3)+missing(w,min(G.hz,S.m(w)-A))-max(0,cut-pool(w))
          for w in range(lo,hi+1))
    V=comb(M,3)+min(-cut,t)
    L=j-1
    count=S.one_label(M,j,D)
    if W1 is not None:count=min(W1,count)
    extra=(q-comb(L,2)+L//2)*count+charges12(M,j,D)+localfee(M,D,k)
    d=(V+extra-base)//q-1
    return 4*(d+3)+1

