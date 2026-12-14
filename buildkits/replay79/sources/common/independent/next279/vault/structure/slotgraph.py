"""Cross-step restrictions for one-label crooked members."""
from functools import cache,lru_cache
from math import gcd,comb
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from crosscuts import separator,bnd,eligible,m,slots
from tworoot import P,virtual,width,missing,pool
@cache
def edges(n,L):
    ret=[]
    for d in range(1,(n-1)//(L-1)+1):
        for e in range(d+1,(n-1)//(L-1)+1):
            g=gcd(d,e);D=d//g;E=e//g;T=bnd(n,g);s=d*E
            # u,v possible multiplicities. Skip if disjoint groups of cores fit.
            def possible(u,v,a):
                spanD=1+(L-1)*D;spanE=1+(L-1)*E
                sepD=(L-2)*D;sepE=(L-2)*E
                U=T-spanD+1;V=T-spanE+1
                if spanD+(u-1)*sepD+spanE+(v-1)*sepE<=T:return True
                allowed=[]
                for diff in range(1-U,V):
                    # Number of common positions of the length L prefixes
                    r=sum(diff<=j*D<=diff+spanE-1 and (j*D-diff)%E==0 for j in range(L))
                    allowed.append(r<=a)
                mask=sum(int(x)<<i for i,x in enumerate(allowed))
                windows=[(mask>>(U-1-k))&((1<<V)-1) for k in range(U)]
                for i in range(U-(u-1)*sepD):
                    for j in ([i] if u==1 else range(i+sepD,U,D)):
                        b=windows[i]&windows[j]
                        if not b:continue
                        if v==1:return True
                        for gap in range(sepE,V,E):
                            if b&(b>>gap):return True
                return False
            for u in range(1,min(2,(bnd(n,d)-2)//(L-2))+1):
                for v in range(1,min(2,(bnd(n,e)-2)//(L-2))+1):
                    if possible(u,v,1):continue
                    val=5 if g>1 else 0
                    if D>1:val+=bnd(n,s)
                    if g%2==0 and D%2==1 and E%2==1 and possible(u,v,2):
                        val+=max(0,bnd(n,s//2)-2)
                    ret.append(((d,u),(e,v),val))
    return ret

@cache
def layout(n,L):
    stars=0
    thresh={}
    for d in range(1,(n-1)//(L-1)+1):
        B=bnd(n,d)
        v=(B-2)//(L-2)
        a=min(2,v)
        j=(B-1)//(L-1)
        excess=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
        W=L-1 if d==1 else d*(L-4)+2
        thresh[d,1]=W
        if a==2:thresh[d,2]=d*(2*L-6)+2
        fee=excess
        if d>=2:
            fee+=max(2*a,a*(d-1))
            fee=max(fee,3*a)+d*(v-a)
        stars+=fee
    return stars,thresh

def row(n,h,D,w,detail=False):
    assert 6<=h<=n and 0<=D<=m(n) and 0<=w<=n
    L=h-1
    fee,W=layout(n,L)
    A=m(n)-D
    S={d:n-w+separator(w,A,d) for d,j in W}
    E={z:eligible(n,D,v) for z,v in W.items()}
    cap={z:min(S[z[0]],E[z]) for z in W}
    candidates=[]
    for a,b,extra in edges(n,L):
        union=min(S[b[0]],max(E[a],E[b]))
        v=cap[a]+cap[b]-union-extra
        if v>0:
            candidates.append((v,a,b))
    total=fee+sum(cap.values())
    used=set()
    for v,a,b in sorted(candidates,reverse=True):
        if a not in used and b not in used:
            used.add(a);used.add(b);total-=v
            if detail:print('saved',a,b,v)
    return total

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
if __name__=='__main__':
    for n,h,D in [(150,12,4540),(150,12,3750),(150,12,3000),(180,13,6200),(150,11,3500)]:
        w=width(m(n)-D)
        print(n,h,D,w,slots(n,h,D),row(n,h,D,w))
