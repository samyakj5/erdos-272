"""Bound the cumulative premium paid by all pairs of disjoint witnesses."""
import cape80 as source
from cape80 import *
@lru_cache(32000)
def totalcost(n,K,t,m,o,z,a,k,h):
    d=n-1
    l,r=arms(n,K,t,m,o,z,a)
    scale=256
    P=h if h>k else k*(k-1)+1
    out=[0]*(P+1)
    for b in range(o+1):
        start=o-b
        V=[0]*(n*n)
        for g in gaps(n,K,t):
            for x in range(n-g):V[x*n+x+g]=scale*(d-x)//(d+g)
        rows=[]
        for x in range(n):
            R=[tuple((x*n+x+g,w)for g,w in mask)for mask in local(n,K,t,x,r[start+x]&((2<<(d-x))-1),True)]
            L=[tuple(((x-g)*n+x,w)for g,w in mask)for mask in local(n,K,t,x,l[start+x]&((2<<x)-1),False)]
            def allone(seq):
                m={}
                for sc in seq:
                    for e,w in sc:m[e]=max(m.get(e,0),w)
                return tuple(m.items())
            rows.append((R,L,allone(R),allone(L)))
        best=[INF]*(P+1)
        for it in range(15):
            val=[];tot=[]
            for right,left,rh,lh in rows:
                u=max(((sum(V[e]*w for e,w in mask),mask)for mask in right),default=(0,()))
                v=max(((sum((scale-V[e])*w for e,w in mask),mask)for mask in left),default=(0,()))
                val.append((u[0]+v[0],u[1],v[1]))
                if it%4==2:
                    upper=sum(V[e]*w for e,w in rh)
                    lower=sum((scale-V[e])*w for e,w in lh)
                    tot.append((u[0],v[0],upper,lower))
            val.sort(reverse=True)
            if tot:
                for j in range(2,P+1):
                    C=comb(j,2)
                    count=(j-1)if h>k else min(k,j//2)*(j-min(k,j//2))
                    repeat=1 if h>k else min((k-1)**2,count)
                    # In a full witness graph each edge x,y is charged at most
                    # once by a specified pair of witnesses.
                    bound=sorted((min(count*x,repeat*X)+min(count*y,repeat*Y)for x,y,X,Y in tot),reverse=True)
                    best[j]=min(best[j],sum(bound)//(scale*C))
            s=0;seq=[0]
            for w,_,_ in val:
                s+=w;seq.append(s)
            for j in range(2,P+1):
                count=(j-1)if h>k else min(k,j//2)*(j-min(k,j//2))
                C=comb(j,2)
                a0,b0=divmod(2*(k-1)*C,count)
                best[j]=min(best[j],(count*seq[a0]+b0*val[a0][0])//(C*scale))
            step=max(1,scale//(6+it))
            for _,P0,Q0 in val[:10]:
                for e,w in P0:V[e]=max(0,V[e]-step)
                for e,w in Q0:V[e]=min(scale,V[e]+step)
        for i in range(2,P+1):out[i]=max(out[i],best[i])
    return tuple(out)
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
        if rows==((k,k,1,0,0),) and L==k+1:
            assert x==y==k-1 and i==1
            P=min(h,(n-1)//(k-1)) if h>k else min(n,1+k*(k-1))
            T=totalcost(n,K,t,m,o,z,A,k,h)
            return max(min(f,base+T[j])-t*(P-j)for j in range(2,P+1))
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
