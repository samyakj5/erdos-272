from sum80 import *
import port80
"""Prices for a complete bipartite hit list, ordered by gap."""

from chainpair import groups,adjust,rebate as group_rebate,phi,width,chains
@cache
def priced(N,t,k,x,g):
    tab={}
    size=k-t+1
    if 1<=g<N and 0<=x<N-g:
        for grp,bd,sz in groups(g):
            if not grp:continue
            U=grp[0][1]
            if sum(len(ps)==1 and u==ps[0]for u,d,ps in U)<2:continue
            step=(1<<g)+sum(1<<d for u,d,ps in U)
            bill=bd*t-sz
            for h,L in grp:
                r=min(t,x//(g//h))+min(t,(N-1-g-x)//(g//h))
                bill+=sum(len(ps)==1 and u//h==ps[0] for u,d,ps in L)*r-group_rebate(h,t,r)
            least=max(2+sz,size+(size+1)//3)
            slots={u:max(least,size+sum(phi(v) for v,e,qs in U if u%v))
                for u,d,ps in U if 1+x//d+(N-1-x)//d>=size}
            best=-1000000
            for v in {least,*slots.values()}:
                if v>N:continue
                raw=bd*t
                for h,L in grp:
                    r=min(t,x//(g//h))+min(t,(N-1-g-x)//(g//h))
                    raw+=r*width(tuple(u//h for u,d,ps in L if slots.get(u,N+1)<=v))
                best=max(best,raw-v+2)
            active=tuple(slots.keys())
            cap=bd*t+2-least
            while active:
                def trial(v):
                    interior=sum(phi(u)for u,d,ps in U if v%u)
                    cost=100000
                    for path in chains(v):
                        amt=bd*t+t-k+2-interior
                        for h,L in grp:
                            r=min(t,x//(g//h))+min(t,(N-1-g-x)//(g//h))
                            amt+=r*width(tuple(u//h for u,d,ps in L if u in active and u not in path))
                        cost=min(cost,amt)
                    return cost
                value,v=min((trial(v),v)for v in active)
                cap=max(cap,value)
                if cap>=min(bill,best):break
                active=tuple(u for u in active if u!=v)
            b=min(bill,best,cap)+k-2-t
            if b>0:tab[step]=max(b,tab.get(step,0))
    return tuple(sorted(tab.items()))


@lru_cache(100000)
def local(n,K,t,x,mask,way):
    opts=[]
    for step,w in unpruned(n,t,K):
        g=step.bit_length()-1
        if mask>>g&1:
            y=x if way else x-g
            b=min(w,dict(priced(n,t,K,y,g)).get(step,0))
            if b>0:opts.append((step,g,b))
    good=[]
    def visit(i,s,C):
        if C:good.append(C)
        for j in range(i,len(opts)):
            a,g,w=opts[j]
            if not a&s:visit(j+1,s|a,C+((g,w),))
    visit(0,0,())
    return good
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
            right=[tuple((x*n+x+g,w)for g,w in mask)for mask in local(n,K,t,x,r[start+x]&((2<<(d-x))-1),True)]
            left=[tuple(((x-g)*n+x,w)for g,w in mask)for mask in local(n,K,t,x,l[start+x]&((2<<x)-1),False)]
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
    if h==k and any(u==v==k and j==k-1 and b==0 and sv==n-k-1 for u,v,j,sv,b in rows):
        old=min(old,F[k]-F[k-1],F[k-1]-F[k-2],n-K+t)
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
