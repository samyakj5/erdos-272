"""One-label coupling through the central interval, with disjoint-saving search."""
from privet import *
from bramble_edges import arc_edges
import garland2
import contextvars
_current=contextvars.ContextVar('mid',default=None)
orig_grid=crochet.chargegrid
orig_edges=crochet.edges
def central_edges(n,L):
    q=_current.get()
    prev=orig_edges(n,L)
    if q is None or 2*q+1>=min(n,35) or L<6:return prev
    return paired_edges(n,L,q)
@cache
def paired_edges(n,L,q):
    out={(a,b):v for a,b,v in orig_edges(n,L)}
    for a,b,c in arc_edges(n,L,q):
        k=(a,b);out[k]=min(c,out.get(k,c))
    return [(a,b,c)for (a,b),c in out.items()]
def middle_grid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg=False):
    tok=_current.set(mid)
    try:return orig_grid(M,L,H,A,o,z,e,w,mid,left,right,charge,m,dbg)
    finally:_current.reset(tok)
def central_match(start,cap,cut,given,E,n,L,dbg):
    if not given:return garland2.revised(start,cap,cut,given,E,n,L,dbg)
    N={};delta={}
    for v,a,b in given:
        u=1<<(2*a[0]+a[1]);w=1<<(2*b[0]+b[1])
        N[u]=N.get(u,0)|w;N[w]=N.get(w,0)|u
        delta[u|w]=v
    full=sum(N)
    score={0:0}
    def mx(mask):
        if mask in score:return score[mask]
        u=mask&-mask
        avail=mask&N[u]
        rest=mask^u
        val=mx(rest)
        while avail:
            v=avail&-avail;avail^=v
            val=max(val,delta[u|v]+mx(rest^v))
        score[mask]=val
        return val
    best=mx(full)
    where=()
    second={d:v-cut[d,2]for (d,s),v in cap.items() if s==2}
    for C,errors,drop in garland2.packages(n,L):
        val=sum(second[d]for d in C)-max(E[d,2] for d in C)-errors
        if val<=0:continue
        val+=mx(full & ~sum(1<<(2*d+2)for d in C))
        if val>best:best=val;where=C
    if dbg:print('mid matching',start-best,where)
    return start-best
crochet.edges=central_edges
crochet.chargegrid=middle_grid
crochet.revised=central_match
crochet.install()
