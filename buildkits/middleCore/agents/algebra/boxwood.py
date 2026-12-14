"""Simultaneously price crooked and regular shorter members."""
from beech import *
from shortfee import reserve as shortreserve
beforebox=stitch.rates
def jointfee(B,L,U,T,reserve,m=INF):
    if B.branch!=1 or reserve!=gain(B) or L!=B.K:
        yield from beforebox(B,L,U,T,reserve,m)
        return
    d=max(0,gain(B)-shortreserve(B.N,L))
    u=max(0,B.N-2-d)
    for q,v in oldrates(B,L,U,T,reserve,m):
        rebate=(q-32)*u//2 if B.K==8 and B.H>8 else 0
        yield q,v-q*d-rebate
stitch.rates=jointfee
