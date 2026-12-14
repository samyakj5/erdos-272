"""Latest-start convention on a shifted ordinary pivot."""
from cloud56 import cap,pen
from functools import lru_cache

@lru_cache(20000)
def fees(n,L,A,T):
    if abs(A-T)<=1:return (0,)*n
    # Reflect to make the longer arm left. Every grid must reach p >= A-1.
    p=max(A,T)-1
    out=[0]*n
    for d in range(2,(n-1)//(L-1)+1):
        best=0
        for residue in range(d):
            v=1+(n-1-residue)//d
            start=max(0,(p-residue+d-1)//d)
            if start<v:best=max(best,cap(v,L)-min(pen(v,L)[start:]))
        out[d]=cap(1+(n-1)//d,L)-best
    return tuple(out)
