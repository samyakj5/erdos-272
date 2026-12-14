from toll import *

@cache
def width(inp):
    if not inp:return 0
    x,*other=inp
    return max(width(tuple(other)), 1+width(tuple(y for y in other if y%x)))

@cache
def adjust(g,t,M,grp):
    D=[u for h,U in grp if h==1 for u,_,__ in U]
    w=width(tuple(D))
    items=[]
    for h,U in grp:
        r=min(2*t,(M-1-g)//(g//h))
        p=sum(len(primes)==1 and u//h==primes[0] for u,d,primes in U)
        items.append((h,p*r,rebate(h,t,r)))
    best=0
    for e in range(1<<len(items)):
        A=B=0
        for i,(h,p,r)in enumerate(items):
            if e>>i&1:
                if any((not e>>j&1) and h%u==0 for j,(u,_,__)in enumerate(items)):break
                A+=p;B+=r
        else:
            best=max(best,(A+w-1)//w-B if w else 0)
    return best

@lru_cache(200)
def layers(M,t):
 P=[]
 for g in range(2,M):
    for grp,bd,sz in groups(g):
        c=bd*t-sz; duties=[]
        for h,U in grp:
            if h==1:duties=[d for u,d,primes in U]
            r=min(2*t,(M-1-g)//(g//h))
            c+=sum(len(primes)==1 and u//h==primes[0] for u,d,primes in U)*r-rebate(h,t,r)
        if c>0:c-=adjust(g,t,M,grp)
        if c>0:P.append((c*120,duties+[g],g))
 return P
@cache
def direct(M,t):
    items=sorted((sum(1<<p for p in ds),a//120)for a,ds,g in layers(M,t))
    items=[(u,p)for u,p in items if all(v==u and p==q or (v&u)!=v or q<p for v,q in items)]
    @cache
    def rec(i,used):
        if i==len(items):return (0,)*9
        s,p=items[i]
        a=rec(i+1,used)
        if s&used:return a
        b=rec(i+1,s|used)
        return (0,)+tuple(max(a[j],p+b[j-1])for j in range(1,9))
    a=rec(0,0)
    return tuple(max(a[i]+a[q-i] for i in range(q+1))for q in range(9))
if __name__=='__main__':
    print(direct(121,2))
    print(direct(121,3))
