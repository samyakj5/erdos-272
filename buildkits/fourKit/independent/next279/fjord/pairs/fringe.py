"""Triple prices near an arithmetic progression, for tworoot.md."""
import sys
from pathlib import Path
from collections import Counter
from functools import cache
from math import comb,gcd
sys.path.insert(0,str(Path(__file__).resolve().parent))
from shortboard import A,phi,shifted,MAX,triple

U=840
def positions(v,y,z,x,L,f):
    """Necessary exterior terms in the smallest AP through y,z,x, or None."""
    lo=min(y,z,x)
    hi=max(y,z,x)
    g=gcd(y-z,x-z)
    if hi-lo>(L-1)*g:return None
    if lo<=0 and lo%g==0:return None
    if hi>=(L+1)*v and (lo-(L+1)*v)%g==0:return None
    H=[]
    for t in range(lo,hi+1,g):
        if t%v or t<v or t>L*v:
            H.append(t)
            if len(H)>f:return None
    return H

@cache
def individual(v,y,L,f):
    base=comb(L,2)
    loads=Counter()
    for i in range(1,L):
        for j in range(i+1,L+1):
            H=positions(v,y,i*v,j*v,L,f)
            if not H:continue
            if len(H)==1:
                base-=1
            else:
                assert y in H and U%(len(H)-1)==0
                for z in H:
                    if z!=y:loads[z]+=U//(len(H)-1)
    net=[]
    for z,g in loads.items():
        missed=sum(positions(v,y,z,i*v,L,f) is None for i in range(1,L+1))
        net.append(max(0,g-U//2*missed))
    net.sort(reverse=True)
    return tuple(U*base-sum(net[:s]) for s in range(f))

@cache
def off(L,f):
    ans=U*comb(L,2)
    for v in range(2,f+2):
        for y in range(v-(L-1)**2,((L+1)*v)//2+1):
            if gcd(v,y)==1:
                ans=min(ans,individual(v,y,L,f)[-1])
    return ans

@cache
def stronger(L,f):
    assert 2<=f<=8
    on=[individual(1,-a,L,f) for a in range(1,f*(L-1))]
    other=off(L,f)
    best=f*other
    for r in range(1,f+1):
        a=sorted([x[r-1] for x in on for _ in range(2)])
        a.extend([U*comb(L,2)]*r)
        best=min(best,sum(a[:r])+(f-r)*other)
    return (best+U-1)//U

@cache
def rates():
    # Minimize over all actual sizes k>=b and all longest lengths L.
    ss=[shifted(l) for l in range(MAX+1)]
    lower=[10**9]*(MAX+2)
    for k in range(MAX,2,-1):
        a=0
        for L in range(k-1,1,-1):
            f=k-L
            a+=phi[L]*A(k,L)
            if f<3:continue
            val=max(a,f*ss[L])
            if 8<=L<=23 and f<=8 and val<550:
                val=max(val,stronger(L,f))
            lower[k]=min(lower[k],val)
        lower[k]=min(lower[k],lower[k+1])
    return lower

@cache
def prices(b):
    l=b-2
    q=min(rates()[b],2*comb(l,2)-2)
    # For fringe two, the basic bound may make the row free of surcharges.
    active=[]
    for L in range(l,MAX-1):
        basic=max(phi[L]*A(L+2,L)+phi[L+1]*A(L+2,L+1),2*shifted(L))
        if basic<q:active.append(L)
    if active:
        q=min(q,min((2*off(L,2))//U for L in active))
    g1=g2=U*comb(l,2)
    offmin=U*comb(l,2)
    for L in active:
        offmin=min(offmin,off(L,2))
        for a in range(1,l-1):
            p=individual(1,-a,L,2)
            g1=min(g1,p[0])
            g2=min(g2,p[1])
    assert 2*offmin>=U*q
    pure=max(0,U*q-2*g2)
    mixed=max(0,2*(U*q-g1-offmin))
    return q,pure,mixed
if __name__=='__main__':
    for b in range(13,31):
        print(b,rates()[b],*prices(b),flush=True)

