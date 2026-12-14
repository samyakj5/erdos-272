"""Project every possible one-label member against the price at step two."""
from bluewater import *
import parityrows, sound
@cache
def labels_on_active(n,L,m):
    slots={}
    masks={}
    for d,v,j,a,W,W2 in crochet.slot_parameters(n,n,L):
        r=sound.savings3(n,d,L,*m)
        cap=[v for v,_ in r]
        mask=[w for _,w in r]
        slots[d,W],slots[d,W2]=cap
        assert W!=W2
        masks[d,1],masks[d,2]=mask
    return slots,masks
@lru_cache(20000)
def charged(n,L,h,A,o,z,e,w,q,a,t,m):
    cap,mask=labels_on_active(n,L,m)
    before=crochet.single
    revise=crochet.revised
    def cell(n,a,t,o,z,e,d,L,W,w):
        return min(cap[d,W],before(n,a,t,o,z,e,d,L,W,w))
    def refined(start,actual,cut,edges,E,n,L,dbg):
        joints=[]
        for x,y,c in crochet.edges(n,L):
            joint=max((u|v).bit_count()for u,v in zip(mask[x],mask[y]))
            val=actual[x]+actual[y]-joint-c-cut[x]-cut[y]
            if val>0:joints.append((val,x,y))
        delta={(x,y):score for score,x,y in edges}
        for score,x,y in joints:delta[x,y]=max(score,delta.get((x,y),0))
        return revise(start,actual,cut,[(v,x,y) for (x,y),v in delta.items()],E,n,L,dbg)
    crochet.single=cell
    crochet.revised=refined
    tok=bramble._current.set(q)
    loc=undertow._rebate.set((h,o,z,w,e,a,t))
    try:return bramble.orig_grid.__wrapped__(n,L,h,A,o,z,e,w,q,a,t,0,INF)
    finally:
        crochet.single=before
        crochet.revised=revise
        bramble._current.reset(tok)
        undertow._rebate.reset(loc)
def projected7(X,l,m):
    n=X.B.N
    G=X.G
    A=max(0,nr.S.m(n)-G.D//4+3)
    return charged(n,l,X.B.H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,m)
