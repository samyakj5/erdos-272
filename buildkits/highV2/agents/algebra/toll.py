import plus
from plus import *
@cache
def groups(g):
    ideals=[]
    ds=div[g]
    def visit(i,D,bd,sz):
        if i==len(ds):
            grp=[]
            for h in (1,*D):
                U=tuple((u,g//u,tuple(pr[u//h]))for u in D if u>h and u%h==0)
                if U:grp.append((h,U))
            ideals.append((tuple(grp),bd,sz))
            return
        u=ds[i]
        if all(u//p==1 or u//p in D for p in pr[u]):
            visit(i+1,D+[u],bd,sz+phi[u])
            visit(i+1,D,bd+int(len(pr[u])>=2),sz)
        else:visit(i+1,D,bd,sz)
    visit(0,[],0,0)
    return ideals
@lru_cache(200)
def ideals(M,t):
 P=[]
 for g in range(2,M):
    for grp,bd,sz in groups(g):
        c=bd*t-sz; duties=[]
        for h,U in grp:
            if h==1:duties=[d for u,d,primes in U]
            r=min(2*t,(M-1-g)//(g//h))
            c+=sum(len(primes)==1 and u//h==primes[0] for u,d,primes in U)*r-rebate(h,t,r)
        if c>0:P.append((c*120,duties+[g],g))
 return P
@lru_cache(100)
def tolls(M,t):
    entries=ideals(M,t)
    fee=[0]*M
    caps=pair_prices(M,t)[:]
    focus=isqrt(16*M)//5
    for rep in range(13):
        top={}
        for c,ds,g in entries:
            amt=c-sum(fee[d] for d in ds)
            if amt>top.get(g,(0,))[0]:top[g]=(amt,ds)
        best=sorted([q for q in top.values() for _ in range(2)],reverse=True)
        c=2*sum(fee)
        for j in range(1,2*M//25+1):
            if j<=len(best):c+=best[j-1][0]
            caps[j]=min(caps[j],c//120)
        # The trial prices alter only the speed and sharpness.
        bonus=[-2]*M
        for v,ds in best[:focus]:
            for d in ds:bonus[d]+=1
        for d,b in enumerate(bonus):
            fee[d]=max(0,fee[d]+(b*100*(t-1))//(8+rep*3))
    return caps
def charged(M,t,k):
    return (M-2)*k-k*(k-1)//2+(tolls(M,t)[k] if t>1 else 0)
plus.star=charged
