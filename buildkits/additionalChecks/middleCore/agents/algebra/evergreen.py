"""Simultaneous pair fees through ten choices in the two-witness alternatives."""
from ashfall import *
import timber, limb
from math import comb
from functools import cache
import witnesses, joint290, ranker, trio, rods, tilt, hull, lantern, oak, center, cedar, fir, arc, plus, twin, tight, corrtest
@cache
def ten(M,t):
    items=sorted((sum(1<<p for p in ds),a//120)for a,ds,g in limb.layers(M,t))
    items=[(u,p)for u,p in items if all(v==u and p==q or (v&u)!=v or q<p for v,q in items)]
    @cache
    def rec(i,used):
        if i==len(items):return (0,)*11
        s,p=items[i]
        a=rec(i+1,used)
        if s&used:return a
        b=rec(i+1,s|used)
        return (0,)+tuple(max(a[j],p+b[j-1])for j in range(1,11))
    a=rec(0,0)
    rec.cache_clear()
    return tuple(max(a[i]+a[q-i] for i in range(q+1))for q in range(11))
def inside(M,t,q):
    if t not in (2,3) or q>10:return timber.prior_cost(M,t,q)
    return (M-2)*q-comb(q,2)+ten(M,t)[q]
for mod in (witnesses,joint290,ranker,trio,rods,tilt,hull,lantern,oak,center,cedar,fir,arc,plus,twin,tight,corrtest):
    mod.star=inside
