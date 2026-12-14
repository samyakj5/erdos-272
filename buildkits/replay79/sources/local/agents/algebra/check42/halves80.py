"""Average central savings over pairs of small witnesses."""
from row80 import *
@lru_cache(65536)
def splitprice(n,o,z,a,b,e):
    M=21 # at least 21 lines
    count=min((comb(i,2)if i>=7 else 0)+(comb(M-i,2)if M-i>=7 else 0)for i in range(M+1))
    assert 10*count>=4*comb(M,2)
    out=[]
    for i in range(min(17,a)):
        x=a-i
        for j in range(min(22,b)):
            y=b-j
            if x*y<=z:continue
            u=min(x,y);g=i+j
            c=visible(n,o,z,u,a+b-g-u,g)
            d=visible(n,o,z,u,a+b-g//2-u,g//2)
            out.append((3*c+2*min(c,d)+4)//5)
    return sorted(out)[e]if e<len(out)else INF

@lru_cache(200000)
def wallet(C,D,n,k,h,L,t,o,z,s,rows,rebate,A,B):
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
        if rows==((k,k,1,0,0),) and L==k+1:
            assert x==y==k-1 and i==1
            P=min(h,(n-1)//(k-1)) if h>k else min(n,1+k*(k-1))
            T=totalcost(n,K,t,m,o,z,A,k,h)
            end=25 if k==h==6 and L==7 else P
            if k==h==6:
                assert all(5*min((comb(i,2)if i>=7 else 0)+(comb(j-i,2)if j-i>=7 else 0)for i in range(j+1))>=2*comb(j,2)for j in range(21,end+1))
                b0=bonus(*rows[0])
                return [(min(f,base+T[j])-t*(P-j),b0+(max(0,C-D) if j>=21 else 0)) for j in range(2,end+1)]
            return max(min(f,base+T[j])-t*(P-j)for j in range(2,end+1))
        bounds=costs2(n,K,t,m,o,z,A)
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
    entries=[]
    if rows==((6,6,1,0,0),) and k==h==6 and L==7:
        entries=pair(5,5,1)
        assert n>=60 and t==2 and R==F[6]
        # m>=26. Complete to a projective plane, sum the 465 pair prices,
        # and separately add the possible deficits of the exceptional traces.
        d={}
        for mask,cost in unpruned(n,t,7):
            g=mask.bit_length()-1
            d[g]=max(d.get(g,0),cost)
        assert F[1]==n-5+max(d.values(),default=0)
        pairs=465*(n-5)+31*sum(d.values())
        line=((n-1)//5+8)*(F[1]-25)
        defect=11*F[1]+30*(F[1]-21)
        # The case of five missing lines through x only occurs for m=26.
        plane=max((pairs+6*line+12*F[1])//21,(pairs+6*line+defect)//21-10)
        entries.append((plane-R,min(k+n,C)))
    if not entries:entries=[(off(*r),bonus(*r))for r in rows]
    top=max(v for v,b in entries)
    return R,top,min(b+top-v for v,b in entries)
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    import port80
    res=port80.gates(B,G,limit,level,refined,dbg,early)
    n=B.N
    if res[0]<=(B.budget4()+G.minimum(n))//4 or G.hi!=G.lo or G.ha!=G.la or G.hi>24:return res
    prev=port80.pool2;original=port80.central
    try:
        C=cellprice(Geometry(B,G,2))
        X=Geometry(B,G,2)
        D=splitprice(n,G.hi,G.hz,X.A,X.T,G.he) if B.K==B.H==6 and B.branch==2 and not B.pair and min(X.A,X.T)>0 else INF
        port80.pool2=lambda *xs:wallet(C,D,*xs)
        port80.central=cellprice
        return min(res,port80.gates(B,G,limit,level,refined,dbg,early))
    finally:port80.pool2=prev;port80.central=original
