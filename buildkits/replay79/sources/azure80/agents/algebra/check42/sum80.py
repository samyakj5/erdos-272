"""Sum endpoint marks by splitting each pair premium into 256 shares."""
from port80 import *
from top80 import gaps,arms,fair
@lru_cache(50000)
def costs2(n,K,t,m,o,z,a):
    d=n-1
    l,r=arms(n,K,t,m,o,z,a)
    scale=256
    out=[0]*(n+1)
    for b in range(o+1):
        start=o-b
        V=[0]*(n*n)
        for g in gaps(n,K,t):
            for x in range(n-g):V[x*n+x+g]=scale*(d-x)//(d+g)
        rows=[]
        for x in range(n):
            right=[tuple((x*n+x+g,w)for g,w in mask)for mask in fair(n,K,t,r[start+x]&((2<<(d-x))-1))]
            left=[tuple(((x-g)*n+x,w)for g,w in mask)for mask in fair(n,K,t,l[start+x]&((2<<x)-1))]
            rows.append((right,left))
        best=[INF]*(n+1)
        for it in range(12):
            val=[]
            for right,left in rows:
                u=max(((sum(V[e]*w for e,w in mask),mask)for mask in right),default=(0,()))
                v=max(((sum((scale-V[e])*w for e,w in mask),mask)for mask in left),default=(0,()))
                val.append((u[0]+v[0],u[1],v[1]))
            val.sort(reverse=True)
            s=0
            for i,(w,_,_)in enumerate(val,1):
                s+=w
                best[i]=min(best[i],s)
            step=max(1,scale//(6+it))
            for _,P,Q in val[:10]:
                for e,w in P:V[e]=max(0,V[e]-step)
                for e,w in Q:V[e]=min(scale,V[e]+step)
        for i in range(1,n+1):out[i]=max(out[i],best[i])
    return tuple(out)
@lru_cache(200000)
def wallet(n,k,h,L,t,o,z,s,rows,rebate,A,B):
    R,O,old=pool2(n,k,h,L,t,o,z,s,rows,rebate,A,B)
    if t!=2 or o>24 or min(A,B)<1 or A+B+o!=n+1:return R,O,old
    K=max(L,h)
    F=rates(n,K,t)
    z=8*((z+7)//8)
    def pair(x,y,i):
        if not x*y:return 0
        m=n-K+t-i-x-y+2
        f=cross(n,K,t,o,z,s,i,x,y)
        if x+y<5:return f
        base=x*y*(n-K+t-i)-y*comb(x,2)-x*comb(y,2)
        bounds=costs2(n,K,t,m,o,z,A)
        if h>k and rows==((k,k,1,0,0),)and L==k+1:
            assert x==y==k-1 and i==1
            P=min(h,(n-1)//(k-1))
            return max(min(f,base+2*bounds[j*x]//(256*j))-t*(P-j)for j in range(2,P+1))
        return min(f,base+bounds[x+y]//256)
    def off(u,v,j,sv,b):
        if b==0:b=j
        w=k-int(h>k)
        return (b-1)*F[w]-w*comb(b,2)+pair(j-b,k-b,b)+pair(u-j,v-j,j)-max(t*sv,rebate)
    return R,min(O,max(off(*r)for r in rows)),old
def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    import port80
    res=port80.gates(B,G,limit,level,refined,dbg,early)
    n=B.N
    if res[0]<=(B.budget4()+G.minimum(n))//4 or G.hi!=G.lo or G.ha!=G.la or G.hi>24:return res
    prev=port80.pool2
    try:
        port80.pool2=wallet
        return min(res,port80.gates(B,G,limit,level,refined,dbg,early))
    finally:port80.pool2=prev
