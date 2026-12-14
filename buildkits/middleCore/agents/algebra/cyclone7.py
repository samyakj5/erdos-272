"""Single placement of every core and an alternative bound for each step."""
from shoalmap7 import *
import shoalmap7, tidecluster6
@lru_cache(20000)
def jointgrid(n,L,h,A,o,z,e,w,q,a,t,m):
    assert L==6 and 42<=n<=79
    cap,mask,totals=tidecluster6.filtered(n,L,a,t,o,z,min(q,n),*m,7,h,e)
    prices={}
    slot={}
    for d,v,j,b,W,W2 in crochet.slot_parameters(n,n,L):
        assert W!=W2
        slot[d,W]=cap[d,1];slot[d,W2]=cap[d,2]
    before=crochet.single;revise=crochet.revised;orig=crochet.fee2
    def cell(n,a,t,o,z,e,d,L,W,w):
        return min(slot[d,W],before(n,a,t,o,z,e,d,L,W,w))
    def tariff(n,d,*args):
        pay=orig(n,d,*args)
        prices[d]=pay[0]
        return pay
    def refined(start,actual,cut,edges,E,n,L,dbg):
        delta={}
        def take(x,y,v):
            if y<x:x,y=y,x
            if v>0:delta[x,y]=max(v,delta.get((x,y),0))
        for score,x,y in edges:take(x,y,score)
        base={d:cost+sum(actual[d,i]-cut[d,i]for i in (1,2))for d,cost in prices.items()}
        assert sum(base.values())==start and base.keys()==totals.keys()
        for d,u in base.items():take((d,1),(d,2),u-max(totals[d]))
        for x,y,c in crochet.edges(n,L):
            joint=max((u|v).bit_count()for u,v in zip(mask[x],mask[y]))
            take(x,y,actual[x]+actual[y]-joint-c-cut[x]-cut[y])
        old=revise(start,actual,cut,[(v,x,y) for (x,y),v in delta.items()],E,n,L,dbg)
        direct=max(sum(min(x,y)for x,y in zip(base.values(),row))for row in zip(*(totals[d]for d in base)))
        return min(old,direct)
    crochet.single=cell;crochet.revised=refined;crochet.fee2=tariff
    tok=bramble._current.set(q);loc=undertow._rebate.set((h,o,z,w,e,a,t))
    try:return bramble.orig_grid.__wrapped__(n,L,h,A,o,z,e,w,q,a,t,0,INF)
    finally:
        crochet.single=before;crochet.revised=revise;crochet.fee2=orig
        bramble._current.reset(tok);undertow._rebate.reset(loc)
def project(X,l,m):
    n=X.B.N;G=X.G
    A=max(0,nr.S.m(n)-G.D//4+3)
    return jointgrid(n,l,X.B.H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,m)
shoalmap7.tidemap7.projected7=project
