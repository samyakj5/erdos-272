"""Column layers and a gap cap on groups with two private singleton choices."""
from functools import lru_cache
@lru_cache(20000)
def slices(A,T,H,b,B,D,o,r,s):
    assert o>=0
    Q=b+r+1
    hi=(A+o-3*r-2*s)//3
    out=[]
    # A right midpoint can occur when g is even, i+2j<T and midpoint >=Q.
    high=[[0]*(B+1)for _ in range(b+2)]
    low=[[0]*(B+1)for _ in range(b+2)]
    ext=[[0]*(B+1)for _ in range(b+2)]
    for k in range(b,0,-1):
        i=k+r
        start=max(Q,T-D//(b+1-k))
        for v in range(1,B+1):
            past=low if k<hi else high
            e=min(v,H//k)
            betal=max(s+1,-((i-2*start)//3))
            ext[k][v]=ext[k+1][v]+max(0,min(s+e,(T+o-1-i)//2)-max(s,(T-1-i)//2))
            high[k][v]=high[k+1][v]
            low[k][v]=low[k+1][v]
            cap=min(s+e,(T-1-i)//2)
            if cap>=betal:past[k][v]+=(cap-betal+1+int((i+betal)%2==0))//2
    for W in range((H+B-1)//B,min(H,b)+1):
        wx=min(hi-1,W)
        first=[0]*(b+1);second=[0]*(b+1);last=[0]*(b+1)
        for k in range(1,W+1):
            u=b+1-k
            for v in range(1,min(B,(H-W+k)//k)+1):
                a=min(H-(k-1)*v,(W-k+1)*v)
                # high: no right singleton except midpoint
                large=max(0,a-max(0,hi-k)*v,max(0,W-max(hi,k)+1))
                large=max(0,large-ext[k][v])
                pen=max(0,large-high[k][v])
                raw=2*a
                first[u]=max(first[u],raw-pen)
                if k<hi:
                    # sum distinct gaps: i+j from k+r+s+1 to X; at most one rich group each
                    gap=min((A+o-r-k-1)//2,wx+r+v+s)-r-k-s+ext[k][v]
                    pen2=max(large,a-gap-low[k][v])
                    pen3=max(large,a-gap)
                else:pen2=pen3=large
                second[u]=max(second[u],raw-pen2)
                last[u]=max(last[u],raw-pen3)
        val=[0]*(D+1)
        for i,x in enumerate(first):
            for j in range(min(b,D-i)+1):val[i+j]=max(val[i+j],x+second[j])
        for i in range(1,b+1):
            x=last[i]
            for j in range(i,D+1):val[j]=max(val[j],val[j-i]+x)
        for j in range(1,D+1):val[j]=max(val[j],val[j-1])
        out.append((W,tuple(val)))
    return tuple(out)
@lru_cache(4000)
def allowance(A,T,H,Q,D,o,r,s,low):
    a=Q-1-r;b=Q-1-s
    if H<=0 or H>a*b:return 0
    x=slices(A,T,H,a,b,D,o,r,s);y=slices(T,A,H,b,a,D,o,s,r)
    cut=min(a,b)*999999
    for W,U in x:
        for V,P in y:
            if W+V>H+1 or W*V<H:continue
            for d in range(max(0,D-low),D+1):
                cap=max(u+v for u,v in zip(U,reversed(P[:d+1])))//2
                cut=min(cut,H*d-min(a,b)*cap)
    return max(cut,0)
