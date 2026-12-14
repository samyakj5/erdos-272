"""All regular lengths at a common step as witnesses in a clipped pair count."""
from trio import *
import ribbon as rb

@cache
def erosion(g,L,j):
    return sum(min(s,g-s+1)-max(0,min(s-j+1,g-s+1)) for s in range(L,g+1))

@cache
def floors(N,k,L):
    d={}
    for h in range(2,(N-1)//(L-1)+1):
        g=1+(N-1)//h
        vals=tuple(erosion(g,L,j) for j in range(1,k+2))
        d[vals]=d.get(vals,0)+1
    return tuple(d.items())

@cache
def points(M,t):
    J=pair_prices(M,t)[1] if t>1 else 0
    v=[0]
    for i in range(2,M):
        for _ in range(i-1):
            v.append(v[-1]+M-i+J)
            if len(v)>2*M:return tuple(v)
    raise ValueError

@cache
def common(M,k,V,t,j):
    return star(M,t,V)+(j-1)*star(M,t,k)-k*comb(j,2)

@lru_cache(80000)
def gaps(M,k,V,t,target):
    # First cell counts that exceed the target at every j=1,...,k
    slots=points(M,t)
    vals=[]
    for j in range(1,k+1):
        b=target-common(M,k,V,t,j)
        lo=0;hi=len(slots)
        while lo<hi:
            mid=(lo+hi)//2
            if slots[mid]-j*mid>b:hi=mid
            else:lo=mid+1
        vals.append(lo)
    return tuple(vals)

def gridloss(B,L,allow):
    table=[gaps(B.M,B.K,B.V,t,x) for t,x in enumerate(allow,1)]
    missing=[max(0,max(v)-comb(max(0,L-j)+1,2))for j,v in enumerate(zip(*table),1)]+[0]
    return sum(v*min(u+y for u,y in zip(f,missing))for f,v in floors(B.N,B.K,L))

def central(B,X,L,allow,need):
    G=X.G;N=B.N;M=B.M;k=B.K
    o=G.hi;z=G.hz;A=X.A;T=X.T
    best=0
    start=isqrt(z)
    if start>=min(A,T):return best
    left=A-1-rb.sideMiss(A,T,z,G.he)
    right=T-1-rb.sideMiss(T,A,z,G.he)
    allowances=[max(x-rb.expense(k,B.V,M,h,t)for t,x in enumerate(allow,1))for h in range(k+1)]
    for inc in (0,3,7,11,16,21,26,32):
        R=start+inc
        if 2*R+L+1>M or R>=min(A,T):break
        C=rb.outer(M,o,z,R)
        hi=M-G.lo-2*R-1
        for j in range(L,min(24,hi+1)+1):
            h=0
            while h<=k and (j-h)*C[j-h]<=allowances[h]:h+=1
            if h<2:break
            best=max(best,rb.coverTax(N,M,L,j,h,hi,left-R,right-R))
            if best>=need:return best
    return best

def subtract(B,X,L,W,upper,given,goal,dbg=False):
    if upper<=goal:return upper
    loss=0
    for repeat in range(3):
        allow=[(goal+given+loss+1)*t-w-1 for t,w in enumerate(W,1)]
        more=gridloss(B,L,allow)
        if dbg:print('arc',L,upper-goal,given,loss,'grid',more)
        if more>=upper-goal:return goal
        if repeat==0 or more<=loss:
            more=max(more,central(B,X,L,allow,upper-goal))
            if dbg:print('arc',L,upper-goal,given,loss,'both',more)
        if more>=upper-goal:return goal
        if more<=loss:break
        loss=more
    return max(goal,upper-loss)

def arc(B,G,goal,level=2,limit=8,dbg=False):
    k=B.K
    if k<7 or B.through or not level:return (INF,0,'arc')
    assert k==B.U and B.branch in (1,2) and 120<=B.N<=B.M and B.V<=max(10,2*B.M//25)
    L=B.lower();X=Geometry(B,G,level)
    stop=min((L-2)//3+1,limit)
    W=[0]+list(accumulate(X.near(i)for i in range(1,stop)))
    old=priced(B,G,level,limit)
    if old[0]<=goal:return old
    rho=bounty(X)
    cost=min((B.cost(t)-rho+w)//t for t,w in enumerate(W,1))
    if B.branch==2 and B.K==B.H==B.V and getattr(B,'pair',False):
        cost=min(cost,min((max(B.cost(t)-rho-t*(B.M-2*k-1),rich(k,B.M,t))+w)//t
                          for t,w in enumerate(W,1)))
    short=0
    given=0
    if B.branch==1:
        base=min(cost,min((adjcost(B,t)+w)//t for t,w in enumerate(W,1)))
        short=subtract(B,X,L,W,base,0,goal,dbg)
        given=gain(B)-k
        if short>goal:return old
    result=subtract(B,X,L,W,cost,given,goal,dbg)
    if result>goal:result=min(result,subtract(B,X,L+1,W,old[0],given,goal,dbg))
    return max(short,result),L,'arc'

def evaluate(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=rb.evaluate(B,G,limit,level,refined,dbg,early)
    if not level:return old
    if early is None:early=(B.budget4()+G.minimum(B.N))//4
    goal=max(early,(B.budget4()+G.D-max(1,(G.D-G.minimum(B.N))//6))//4)
    if old[0]<=goal:return old
    return min(old,arc(B,G,goal,level,limit,dbg))
if __name__=='__main__':
    import turn
    verifier.estimate=evaluate
    r=rb.march.sweep_group(*[int(x)for x in sys.argv if x.isdigit()])
    if r:sys.exit(2)
