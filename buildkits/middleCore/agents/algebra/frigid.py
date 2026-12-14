"""Simultaneous step costs for five exterior units."""
from quill import *
import quill,limb
from math import comb
@cache
def surcharge5(n):
    entries=limb.layers(n,5)
    fee=[0]*n
    caps=[0]+[10**9]*10
    for rep in range(48):
        best={}
        for c,ds,g in entries:
            v=c-sum(fee[d] for d in ds)
            if v>best.get(g,(0,))[0]:best[g]=(v,ds)
        order=sorted((x for x in best.values()for _ in range(2)),reverse=True)
        c=2*sum(fee)
        for i in range(1,11):
            if i<=len(order):c+=order[i-1][0]
            caps[i]=min(caps[i],c//120)
        change=[-2]*n
        for v,ds in order[:8]:
            for d in ds:change[d]+=1
        for d in range(1,n):
            fee[d]=max(0,fee[d]+(change[d]*1600)//(10+rep))
    return caps
def cold5(n,h):
    return min(quill.inside(n,5,h),h*(n-2)-comb(h,2)+surcharge5(n)[h])
quill.cold=cold5
