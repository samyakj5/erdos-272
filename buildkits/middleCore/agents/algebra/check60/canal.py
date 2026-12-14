"""Use the common anchored position on both sides of a clipped profile."""
from harbor import *
import towline
stationary=trellis.direct
@cache
def located(N,t,k,height=9):
    old=stationary(N,t,k,height)
    if t!=2 or not 60<=N<=119 or k not in (7,8):return old
    values=towline.direct(N,t,k,height)
    assert len(values)==len(old)
    out=tuple(map(min,values,old))
    assert all(b>=a-(k-4)for a,b in zip(out,out[1:]))
    return out
trellis.direct=located
