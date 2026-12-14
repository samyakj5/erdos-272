"""Refinement of slotgraph for a shorter side of the ordinary endpoint matrix."""
from slotgraph import *
from math import isqrt
@cache
def tightened(w,A,d):
    a=separator(w,A,d)
    if w+1<2*d or A<=max(4*d*d,d*(w+1-d)):return a
    q=A-d*(w+1-d)
    u=w+1-2*d-isqrt(4*q-1)
    v=2*w+2-2*d-(A+d-1)//d
    return min(a,max(u,v))


@cache
def savings_order(n,L):
    graph=edges(n,L)
    w=layout(n,L)[1]
    idx={a:i for i,a in enumerate(w)}
    names=[(idx[a],idx[b]) for a,b,v in graph]
    masks=[(1<<i)|(1<<j) for i,j in names]
    deg=[sum(i in e for e in names) for i in range(len(idx))]
    weight=[deg[i]+deg[j] for i,j in names]
    return masks,weight

def row(n,h,D,w,detail=False):
    L=h-1
    fee,W=layout(n,L)
    A=m(n)-D
    S={d:n-w+tightened(w,A,d) for d,j in W}
    E={z:eligible(n,D,v) for z,v in W.items()}
    cap={z:min(S[z[0]],E[z]) for z in W}
    masks,wt=savings_order(n,L)
    candidates=[]
    for i,(a,b,extra) in enumerate(edges(n,L)):
        val=cap[a]+cap[b]-min(S[b[0]],max(E[a],E[b]))-extra
        if val>0:
            candidates.append((val,i))
    total=fee+sum(cap.values())
    def greedy(key):
        used=0
        ex=0
        for v,i in sorted(candidates,key=key,reverse=True):
            if not used&masks[i]:
                used|=masks[i];ex+=v
        return ex
    val=max(greedy(None),greedy(lambda p:p[0]*16//wt[p[1]]),greedy(lambda p:(-wt[p[1]],p[0])))
    return total-val

@cache
def starcap(n,k,D,w):
    A=m(n)-D
    return max(min(n-w+tightened(w,A,d),eligible(n,D,k-2 if d==1 else d*(k-5)+2)) for d in range(1,(n-1)//(k-2)+1))


@lru_cache(50000)
def packages(n,h,D,spacing=10):
    L=h-1
    A=m(n)-D
    def package(lo,hi):
        cut=virtual(n)
        def cov(w):
            B=comb(w,3)-missing(w,m(w)-A) if A>0 else 0
            return B+max(0,cut-min(pool(w),B*7//40))
        v=comb(n,3)-max(cut,min(map(cov,range(lo,hi+1))))
        return row(n,h,D,hi),v
    if A==0:return [package(n,n)]
    return [package(lo,min(n,lo+spacing-1)) for lo in range(width(A),n+1,spacing)]
