"""Coverage inside each outer-pair class."""
import arc as _arc
from arc import *
from math import gcd

@cache
def fixedfee(M,t,d,q):
    if t==1:return 0
    a=1
    for p in div[d]:
        if gcd(p,q)==1:a=max(a,p)
    if a==1 or a in pr[a]:return 0
    val=0
    for grp,bd,sz in ideal_groups(a):
        c=bd*t-sz
        for h,p in grp:
            r=min(2*t,(M-1-q*d)//(q*d//h))
            c+=p*r-rebate(h,t,r)
        val=max(val,c)
    return val

@cache
def rectangle(x,y,r):
    return sum(max(0,y-max(0,r-a))for a in range(x))

@cache
def centerloss(g,L,j,dep):
    return sum(max(0,min(s-j+1,g-s+1)-dep-1)for s in range(L,g+1))

@cache
def depth(g,L,j,m):
    D=0
    while centerloss(g,L,j,D)>m:D+=1
    return D

def absent(D,g0,L,j,x,y,m,q):
    r=L-j
    bx=D+1-max(y,r-x)
    by=D+1-max(x,r-y)
    c1=m//bx if bx>0 else g0
    c2=m//by if by>0 else g0
    v=max(0,D-x-c1,D-y-c2,2*D-x-y-c1-c2,g0-q-1-c1-c2)
    return v-v//q

@lru_cache(500000)
def capacity(N,M,L,j,d,m,t):
    g=1+(N-1)//d;g0=N//d
    D=depth(g,L,j,m)
    r=max(0,L-j)
    vals=[];cost=0
    for x in range(1,min((M-1)//d-j+1,r+m)+1):
        for y in range(1,x+1):
            a=rectangle(x,y,r)
            q=x+y+j-1
            if a>m or d*q>=M:break
            w=M-q-1+fixedfee(M,t,d,q)-absent(D,g0,L,j,x,y,m-a,q)
            if not a:cost+=w*(1+(x!=y))
            else:
                vals.append(w)
                if x!=y:vals.append(w)
    return cost+sum(sorted(vals,reverse=True)[:m])

def cavity(B,L,allow,dbg=False):
    M=B.M;N=B.N;k=B.K
    table=[gaps(M,k,B.V,t,x)for t,x in enumerate(allow,1)]
    base=[max(0,max(v)-comb(max(0,L-j)+1,2))for j,v in enumerate(zip(*table),1)]
    lost=0
    for d in range(2,(N-1)//(L-1)+1):
        g=1+(N-1)//d
        def debt(j):return erosion(g,L,j)
        old=min([debt(k+1)]+[debt(j)+e for j,e in enumerate(base,1)])
        best=debt(k+1)
        for j,v in enumerate(base,1):
            e=debt(j)
            if e+v>=best:continue
            if d>=10:
                best=e+v;continue
            hi=min(best-e,80)
            lo=v
            while lo<hi:
                m=(lo+hi)//2
                test=any(capacity(N,M,L,j,d,m,t)+common(M,k,B.V,t,j)<=w for t,w in enumerate(allow,1))
                if test:lo=m+1
                else:hi=m
            best=e+lo
        lost+=best
        if dbg:print('d',d,'g',g,'initial',old,'new',best)
    return lost

def cavity_estimate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=_arc.evaluate(B,G,limit,level,refined,dbg,early)
    if not level:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//6))//4)
    if old[0]<=goal:return old
    _arc.gridloss=cavity
    try:
        value=_arc.arc(B,G,goal,level,limit,dbg)
    finally:_arc.gridloss=gridloss
    return min(old,(*value[:2],'cavity'))

if __name__=='__main__':
    import turn
    verifier.estimate=cavity_estimate
    r=rb.march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
