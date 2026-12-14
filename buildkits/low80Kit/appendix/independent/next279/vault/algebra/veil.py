"""Covered ordinary trace orders within an outer-pair class."""
from lensgrid import *
import cavity as cv
import arc as ar

@cache
def widthorder(d,q):
    a=max([1]+[u for u in div[d]if gcd(u,q)==1])
    return 1+widthc(a)

@lru_cache(800000)
def ordinary_fee(N,M,o,z,d,k,q):
    # k is the number of grid points guaranteed on each outside arm.
    K=d*k+1-o
    if K<=0:return INF
    E=max(K,N+1-o-d*q-K)
    if K*E<=z:return INF
    if z<=K*(E-K):u=z//K
    else:u=K+E-ceilroot(4*(K*E-z))
    return (o+u)*widthorder(d,q)

@lru_cache(90000)
def intrinsic(N,M,L,j,d,m,t):
    g=1+(N-1)//d;g0=N//d
    D=cv.depth(g,L,j,m)
    r=max(0,L-j)
    cells=[]
    for x in range(1,min((M-1)//d-j+1,r+m)+1):
        for y in range(1,x+1):
            a=cv.rectangle(x,y,r)
            q=x+y+j-1
            if a>m or d*q>=M:break
            w=M-q-1+cv.fixedfee(M,t,d,q)-cv.absent(D,g0,L,j,x,y,m-a,q)
            cells.append((not a,1+(x!=y),D-x,q,w))
    return tuple(cells)

def capacity(B,G,L,j,d,m,t):
    M=B.M;N=B.N
    vals=[];base=0
    for zero,mult,k,q,w in intrinsic(N,M,L,j,d,m,t):
        v=min(w,ordinary_fee(N,M,G.hi,G.hz,d,k,q))
        if zero:base+=mult*v
        else:
            vals.append(v)
            if mult==2:vals.append(v)
    return base+sum(sorted(vals,reverse=True)[:m])

def sector(B,G,L,allow,dbg=False,bygrid=False):
    M=B.M;N=B.N;k=B.K
    table=[ar.gaps(M,k,B.V,t,x)for t,x in enumerate(allow,1)]
    base=[max(0,max(v)-comb(max(0,L-j)+1,2))for j,v in enumerate(zip(*table),1)]
    values=[0,0]
    for d in range(2,(N-1)//(L-1)+1):
        g=1+(N-1)//d
        def debt(j):return ar.erosion(g,L,j)
        best=debt(k+1)
        what=k+1
        for j,v in enumerate(base,1):
            e=debt(j)
            if e+v>=best:continue
            if d>=10:
                best=e+v;what=j;continue
            hi=min(best-e,100)
            lo=v
            while lo<hi:
                m=(lo+hi)//2
                test=any(capacity(B,G,L,j,d,m,t)+ar.common(M,k,B.V,t,j)<=w for t,w in enumerate(allow,1))
                if test:lo=m+1
                else:hi=m
            if best>e+lo:what=j
            best=e+lo
        values.append(best)
        if dbg:print('veil',d,g,L,what,best)
    return values if bygrid else sum(values)

def revised(B,G,goal,level=2,limit=8,dbg=False):
    def project(B,L,allow):return sector(B,G,L,allow)
    ar.gridloss=project
    try:return powerful(B,G,goal,level,limit,dbg)
    finally:ar.gridloss=cv.gridloss
