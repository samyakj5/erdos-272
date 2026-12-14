"""Separate central depths on each term of the common intersection.
Use peeling for all outer-pair classes whose admissible orders form a chain."""
from filbert import *
from math import gcd
@lru_cache(250000)
def stepped(n,V,j,d,D,o,z,R):
    if R<=0:return 0
    left=d*D+1-o
    right=max(left,(n+2-o-(j-1)*d)//2)
    discounts=[]
    for i in range(j):
        a=min(left+i*d,right+(j-1-i)*d)
        if a<=0 or a*R<=z:continue
        x,y=sorted((a,R))
        u=z//x if z<=x*(y-x)else x+y-ceilroot(4*(x*y-z))
        gap=n-d*(D+min(i,j-1-i))-R
        if gap<1:continue
        cap=min((o+u)*fk.center.capray(gap),profile(n,(gap+1)//2,o+u))
        discounts.append(n-1-V-cap)
    val=sum(max(0,a-i)for i,a in enumerate(sorted(discounts),j-len(discounts)))
    return max(val,covered(n,V,j,d,D,o,z,R))
@lru_cache(14000)
def adjusted(n,L,j,d,m,t):
    assert 2<=d<=9 and 1<=t<=4
    B=[]
    for D,rem,items in fk.pre(n,L,j,d,m):
        v=items[:]
        for i in range(0,len(v),5):
            q=v[i+3]//d
            if d!=6 or gcd(q,6)>1:
                v[i]=max(0,v[i]-fk.fee(n,d,q)-(L-t-2))
        B.append((D,rem,v))
    return B
@lru_cache(160000)
def field(n,o,z,L,j,d,m,t):
    vals=[]
    for D,rem,items in adjusted(n,L,j,d,m,t):
        if '--boost' in fk.sys.argv:
            v=fk.kernel(n,o,z,len(items)//5,rem,items.buffer_info()[0])
            if '--audit' in fk.sys.argv:assert v==fk.reference(n,o,z,items,rem)
        else:v=fk.reference(n,o,z,items,rem)
        vals.append((D,v))
    return tuple(vals)
@lru_cache(250000)
def strongbound(n,k,V,L,d,o,z,R,low,threshold,t):
    g=1+(n-1)//d
    best=fk.ar.erosion(g,L,k+1)
    for j,(v,b) in enumerate(zip(low,threshold),1):
        e=fk.ar.erosion(g,L,j)
        if e>=best:break
        if e+v>=best:continue
        if d>9:
            best=e+v;continue
        hi=min(best-e,125)
        lo=v
        while lo<hi:
            m=(lo+hi)//2
            fields=field(n,o,z,L,j,d,m,t)
            if all(cap<=b+stepped(n,V,j,d,D,o,z,R)for D,cap in fields):lo=m+1
            else:hi=m
        best=e+lo
    return best
def climb(B,G,L,allow):
    n=B.N;k=B.K;V=B.V
    assert B.lower()==L and 1<=len(allow)<=4 and L>=7 and V<=10 and n==B.M
    X=Geometry(B,G);R=max(0,min(X.A,X.T)-X.mid)
    lo,T=fk.base(n,k,V,L,tuple(allow))
    if len(allow)>=2:
        rates=trellis.direct(n,2,L,10)
        C=lambda q:q*(n-2)-comb(q,2)+rates[q]
        T=tuple(max(t,allow[1]-C(V)-(j-1)*C(k)+k*comb(j,2)-j*(L-4))for j,t in enumerate(T,1))
    o=G.hi;z=G.hz
    return [0,0]+[strongbound(n,k,V,L,d,o,z,R,lo,T,len(allow))for d in range(2,(n-1)//(L-1)+1)]
for mod in (stitch,acacia,pinecone,hickory):mod.stepcosts=climb
