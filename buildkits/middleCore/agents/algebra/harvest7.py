"""Single placement of every core and an alternative bound for each step."""
from cyclone7 import *
import shoalmap7, harvestnative7
@lru_cache(20000)
def jointgrid(n,L,h,A,o,z,e,w,q,a,t,m):
    assert L==6 and 42<=n<=79
    cap,mask,totals=harvestnative7.filtered(n,a,t,o,z,e,min(q,n),h,*m)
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
def aggregate(X,n,i,c,rho,raw,goal,g,held,t,u,dbg):
    s=held[2];r=held[3]
    G=X.G
    exact=(G.lo==G.hi and X.A+X.T==n-G.hi+1 and min(X.A,X.T)>0 and G.hi<=60)
    A=max(0,nr.S.m(n)-G.D//4+3)
    def project(low,high,p):
        if not exact:return deepchannel.projected7(X,6,(s+high,r+p-low))
        return jointgrid(n,6,X.B.H,A,G.hi,G.hz,G.he,n-G.lo,X.mid,X.A,X.T,
            (tuple(held),low,high,p,(0,1,7,14,5,3)[i]))
    pair=min(raw,(c-rho+u)//2)-goal-g-sum(held)-1
    if pair>256 or t-s>256:return False
    def block(low,high,p):
        while high>=low and p>=low:
            high=min(high,p)
            x=min(u,project(low,high,p))
            rr=min(raw,bay.rowprice(X.B,X.G,x)) if i==0 else newraw(X.B,X.G,x,i,raw)
            q=min(rr,(c-rho+x)//2)-goal-g-sum(held)-1
            if dbg:print('block',s,r,low,high,p,'cap',x,rr,'res',q)
            if q>=p:
                if low==high:return False
                mid=(low+high)//2
                return block(low,mid,p) and block(mid+1,high,p)
            p=q
        return True
    return block(0,t-s,pair)
shoalmap7.aggregate=aggregate
