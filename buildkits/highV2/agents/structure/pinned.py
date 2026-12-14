"""Width-conditioned one-label counts."""
from capacity import *

def narrow(n,H,D,lo,hi):
    initial=eligible(n,D,H)
    if lo<=0:return initial
    exterior=n-lo
    t=H-exterior
    if t<=0:return initial
    defect=m(hi)-m(n)+D
    assert defect>=0
    extra=defect//t+t if defect>=t*t else 2*t-1-isqrt(4*(t*t-defect)-1)
    return min(initial,exterior+extra)

@lru_cache(60000)
def row2(n,h,D,lo,hi):
    L=h-1
    fee,W=layout(n,L)
    A=m(n)-D
    S={d:n-hi+tightened(hi,A,d) for d,j in W}
    def bound(z,v):
        d,j=z
        if j==1 and d>1:v=max(v,min((L-3)*d+1,max((L-4)*d+2,n+1-(L-1)*d)))
        return narrow(n,v,D,lo,hi)
    E={z:bound(z,v) for z,v in W.items()}
    cap={z:min(S[z[0]],E[z]) for z in W}
    for d,j in W:
        if j==2:
            extra=0 if d%2 else 3
            h2=(2*L-5)*d+2
            avail=0 if bnd(n,d)<2*L-1 else narrow(n,h2,D,lo,hi)
            cap[d,j]=min(cap[d,j],avail+extra)
    masks,wt=savings_order(n,L)
    candidates=[]
    for i,(a,b,extra) in enumerate(edges(n,L)):
        val=cap[a]+cap[b]-min(S[b[0]],max(E[a],E[b]))-extra
        if val>0:candidates.append((val,i))
    total=fee+sum(cap.values())
    def greedy(key):
        used=0;g=0
        for v,i in sorted(candidates,key=key,reverse=True):
            if not used&masks[i]:
                used|=masks[i];g+=v
        return g
    return total-max(greedy(None),greedy(lambda p:p[0]*16//wt[p[1]]),greedy(lambda p:(-wt[p[1]],p[0])))

@lru_cache(10000)
def packages2(n,h,D,spacing=5):
    A=m(n)-D
    def pack(lo,hi):
        cut=virtual(n)
        def covered(w):
            B=comb(w,3)-missing(w,m(w)-A) if A>0 else 0
            return B+max(0,cut-min(pool(w),B*7//40))
        v=comb(n,3)-max(cut,min(map(covered,range(lo,hi+1))))
        return row2(n,h,D,lo,hi),v
    if A==0:return [pack(0,n)]
    return [pack(lo,min(n,lo+spacing-1)) for lo in range(width(A),n+1,spacing)]
