"""Sharp integer target and separate central marginal for each list."""
from rim80 import *
import port80
def cellprice(X):
    n=X.B.N;G=X.G
    if G.hi==G.lo and G.la==G.ha and min(X.A,X.T)>0 and X.A+X.T+G.hi==n+1:
        return min(central(X),bestcell(n,G.hi,G.hz,X.A,X.T,G.he,16,2))
    return central(X)
@lru_cache(200000)
def wallet(n,k,h,L,t,o,z,s,rows,rebate,A,B):
    R,O,old=pool2(n,k,h,L,t,o,z,s,rows,rebate,A,B)
    if t!=2 or o>24 or min(A,B)<1 or A+B+o!=n+1:return R,O,old
    K=max(L,h)
    F=rates(n,K,t)
    exact=z
    z=8*((z+7)//8)
    def pair(x,y,i):
        if not x*y:return 0
        m=n-K+t-i-x-y+2
        f=cross(n,K,t,o,exact,s,i,x,y)
        if x+y<5:return f
        base=x*y*(n-K+t-i)-y*comb(x,2)-x*comb(y,2)
        bounds=costs2(n,K,t,m,o,z,A)
        if h>k and rows==((k,k,1,0,0),)and L==k+1:
            assert x==y==k-1 and i==1
            P=min(h,(n-1)//(k-1))
            return max(min(f,base+2*bounds[j*x]//(256*j))-t*(P-j)for j in range(2,P+1))
        if h==k and rows==((k,k,1,0,0),) and L==k+1:
            assert x==y==k-1 and i==1
            P=min(n,1+k*(k-1))
            def ticket(j):
                w=min(k,j//2)
                r=(k-1)*j*(j-1)//(w*(j-w))
                assert 2*(k-1)<=r<=n
                return min(f,base+2*(k-1)*bounds[r]//(256*r))-t*(P-j)
            return max(ticket(j)for j in range(2,P+1))
        return min(f,base+bounds[x+y]//256)
    def off(u,v,j,sv,b):
        if h==k and u==v==k and j==k-1 and b==0 and sv==n-k-1:
            return pair(j,k,0)+pair(1,1,j)-max(t*sv,rebate)-R
        if b==0:b=j
        w=k-int(h>k)
        return (b-1)*F[w]-w*comb(b,2)+pair(j-b,k-b,b)+pair(u-j,v-j,j)-max(t*sv,rebate)
    def bonus(u,v,j,sv,b):
        def edge(x,y,i):
            if not x*y:return INF
            if x==y==1:return pair(1,1,i)
            return min(F[x]-F[x-1]+x-1,F[y]-F[y-1]+y-1,n-K+t)-i
        if h==k and u==v==k and j==k-1 and b==0 and sv==n-k-1:
            return min(edge(j,k,0),edge(1,1,j))
        if not b:b=j
        f=R-rates(n,L,t)[h-1]+h-1
        if h>k and b>1:f=min(f,F[k-1]-F[k-2]+k-3)
        return min(f,edge(j-b,k-b,b),edge(u-j,v-j,j))
    entries=[(off(*r),bonus(*r))for r in rows]
    top=max(v for v,b in entries)
    return R,top,min(b+top-v for v,b in entries)
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    import port80
    res=port80.gates(B,G,limit,level,refined,dbg,early)
    n=B.N
    if res[0]<=(B.budget4()+G.minimum(n))//4 or G.hi!=G.lo or G.ha!=G.la or G.hi>24:return res
    prev=port80.pool2;original=port80.central
    try:
        port80.pool2=wallet
        port80.central=cellprice
        return min(res,port80.gates(B,G,limit,level,refined,dbg,early))
    finally:port80.pool2=prev;port80.central=original
