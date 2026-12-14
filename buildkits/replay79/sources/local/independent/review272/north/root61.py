"""Supplementary count for k=6 via private pairs at c."""
from delta61 import *
import delta61,sys

@lru_cache(500000)
def four(n,L,d,o,z):
    if n!=61 or L!=6 or d<=0 or o>=n:
        return sharpen(n,L,d,o,z)
    return min(sharpen(n,L,d,o,z),max(
        (v*(119-v)//2-max(0,(v-1)//2)+z-d*(v-o)+75)//4
        for v in range(o,min(o+z//d,n-1)+1)))
def install():
    for name in ('mark80','port80','track61','joint61','nearest61','strand80','silt61','tide61','bay61'):
        mod=sys.modules.get(name)
        if mod and getattr(mod,'marks',None) is sharpen:mod.marks=four
    assert mark80.central_bounds.__globals__['marks'] is four
    assert nearest61.joint.__globals__['marks'] is four
install()

@lru_cache(500000)
def slots(n,d,o,z):
    if d<=0 or o>=n:return 1740
    return min(1740,max(v*(119-v)//2-max(0,(v-1)//2)+z-d*(v-o) for v in range(o,min(o+z//d,n-1)+1)))

def rescue(n,h,L,x,y,r,held,restricted,o,z,e,off,top,goal,loss,dbg,budget2=INF,rw=INF):
    if n==61 and L==6:
        N=goal+loss+1-off
        B=max(2*N-rw,2*(goal+loss+1)-budget2)
        P=slots(n,x-r,o,z)
        A2=rates(n,L,2)[h]
        M2=2*N+3*B-P-140
        if 4*N>P+75 or M2>A2+2*h:return True
        if dbg:print('reserve',r,x,y,N,B,P,A2,M2,'margin',A2+2*h-M2)
        # Along further increases of loss the same test still bounds
        # the one and two prepaid partner costs, with this increment.
        budget2=min(budget2,2*(goal+loss+1)-M2+2*(h-1))
    return bay61.rescue(n,h,L,x,y,r,held,restricted,o,z,e,off,top,goal,loss,dbg,budget2,rw)

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=nearest61.rescue
    try:
        nearest61.rescue=rescue
        return silt61.gates(B,G,limit,level,refined,dbg,early)
    finally:
        nearest61.rescue=old

