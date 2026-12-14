"""The first-slot cap may use a bound for the whole residue star after subtracting its fixed fee."""
from bilge import *
import bramble,crochet,contextvars
_rebate=contextvars.ContextVar('rebate',default=None)
def get_grid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg=False):
    tok=_rebate.set((H,o,z,w,e,left,right))
    try:return bramble.middle_grid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg)
    finally:_rebate.reset(tok)
def fullcap(n,d,L,H,o,z,w,e,a,t,m,q):
    b=(n+d-1)//d
    if d<2 or b>2*L-3:return m
    leaves=max(0,min(H-1,d-1,n-(L-1)*d-1))
    full=max(3,leaves)
    r=max(0,L-(w+d-1)//d)
    few=m+1
    tri=min(m+3,3*b+3)
    many=max(2*H,min(m-1,q-r)+leaves)
    return max(0,min(m,max(few,tri,many)-full))
def rebate(start,cap,cut,given,E,n,L,dbg):
    g=_rebate.get()
    if g is not None and L>=6:
        delta={}
        for key,m in cap.items():
            d,s=key
            if s==2 or not m:continue
            x=fullcap(n,d,L,*g,m,E[key])
            if x<m:delta[key]=m-x
        if delta:
            if dbg:print('Rebates',delta)
            start-=sum(delta.values())
            cap={k:u-delta.get(k,0) for k,u in cap.items()}
            given=[(u,a,b)for v,a,b in given if (u:=v-delta.get(a,0)-delta.get(b,0))>0]
    return bramble.central_match(start,cap,cut,given,E,n,L,dbg)
crochet.chargegrid=get_grid
crochet.revised=rebate
crochet.install()
