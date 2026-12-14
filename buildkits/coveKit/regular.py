"""Integer arithmetic for the regular allocation, blockers and the preliminary bounds."""
from collections import Counter
from functools import cache, lru_cache
from itertools import combinations, product
from math import gcd, isqrt, prod

if not __debug__:
    raise RuntimeError("Use Python with assertions enabled.")

PRIMES=tuple(p for p in range(2,300) if all(p%d for d in range(2,isqrt(p)+1)))
U_SMALL=(110,120,115,105,100,125,130,135,140)
WIDTH={105:99,110:78,115:56,120:52}


def C(v):
    return v*(v-1)//2


def target(n):
    return C(n)+(n+3)//4


def f(m,v):
    if v<m:
        return 0
    if v<=2*m-3:
        return C(v-m+2)
    return (v+1)**2//4-C(m)


@cache
def regular(n):
    return sum(f(3,1+(n-1)//b) for b in range(1,(n+1)//2))


@cache
def families(t):
    """Nonempty choices of at most one power per prime."""
    def options(p):
        yield 0
        x=p
        while x<=t:
            yield x
            x*=p
    return [tuple(sorted(x for x in values if x)) for values in product(
        *(options(p) for p in PRIMES if p<=t)) if any(values)]


@cache
def subsets(M):
    return tuple((prod(z),1 if i%2 else -1)
                 for i in range(1,len(M)+1) for z in combinations(M,i) if prod(z)<=298)


@lru_cache(maxsize=8192)
def blockers(n,m,M,R=None):
    """Blocked avoiding steps and 100 times the upper bound on H-D."""
    N=n-1
    t=N//(m-1)
    ds=[b for b in range(2,t+1) if any(b%q==0 for q in M)]
    if R is None:
        lower=lambda b: max(0,n//b-1)
        upper=lambda b: N//b
    else:
        lower=upper=lambda b: R//b+(N-R)//b
    if R is None:
        D=sum(sign*C(lower(b) if sign>0 else upper(b)) for b,sign in subsets(M))
    else:
        D=sum(primitive(R//d,(N-R)//d) for d in range(2,N//2+1) if any(d%q==0 for q in M))
    H=sum(upper(a*z)*upper(b*z) for a,b,z in combinations(M,3))
    return ds,100*(H-D)


# Coprimality prefix sums and the two variants of the single-step bound.
P=[[0]*101 for _ in range(101)]
for i in range(1,101):
    for j in range(1,101):
        P[i][j]=P[i-1][j]+P[i][j-1]-P[i-1][j-1]+int(gcd(i,j)==1)


def primitive(l,r):
    return (P[l][l]+P[r][r]-int(l>0)-int(r>0))//2+P[l][r]


def segment(a,b):
    return (P[a][a]+P[b][b]-2*P[a][b])//2


@cache
def idle(l,r,u):
    if l<0 or r<0:
        return 0
    raw=(l+1)*(r+1)-1-int(l>0)-int(r>0)
    return max(u*raw-100*primitive(l,r),idle(l-1,r,u),idle(l,r-1,u))


@lru_cache(maxsize=4096)
def through(l,r,g,u):
    return (-10**9,)*g+tuple(max(
        u*((j+1)*(v-g+1)-int(g==1))-100*primitive(j,v)
        for j in range(l+1)) for v in range(g,r+1))


def windows(l,r,i,g,u):
    """Extreme starts alpha,i and ends j,beta. Every rooted interval reaches g."""
    assert 1<=i<=g<=r
    Z=through(l,r,g,u)
    prefix=-10**9
    for j in range(g,r+1):
        prefix=max(prefix,Z[j])
        for alpha in range(1,i+1):
            left=segment(alpha-1,i-1)
            add=max(0,prefix+100*left)
            for beta in range(j,r+1):
                cross=P[i-1][beta]-P[i-1][j]-P[alpha-1][beta]+P[alpha-1][j]
                active=left+segment(j,beta)+cross
                add=max(add,Z[beta]+100*active)
                yield j,alpha,beta,u*(i-alpha+1)*(beta-j+1)-100*active+add


@cache
def profiles(w,u):
    table=[[0]*(w+2) for _ in range(w+1)]
    for i in range(1,w+1):
        for j,a,b,val in windows(w,w,i,i,u):
            k=min(j-a+1,b-i+1)
            table[b][k]=max(table[b][k],val)
    for r in range(1,w+1):
        for k in range(w,0,-1):
            table[r][k]=max(table[r][k],table[r][k+1],table[r-1][k])
    return table


@cache
def reach(w,u):
    if w<2:
        return 0
    if w>100:
        assert u==105
        return 25  # Window.go
    return max(reach(w-1,u), max(u*((w-r+1)*r-1)-100*primitive(w-r,r) for r in range(1,w+1)))


@cache
def cost(w,m,u,aligned,limit):
    if not aligned:
        if w>75 and u==105:
            return 330  # Window.go
        assert w<=100
        return max(idle(l,w-l,u) for l in range(w+1))
    a=reach(w,u)
    if w<m:
        return a
    if w<=limit:
        b=profiles(limit,u)[w][m]
    else:
        assert u==105 and 100<=w<=298
        b=1140+100*sum(p<=w//2 for p in PRIMES)  # Window.go
    return max(a,min(a+u*f(m,w),b))


def goal(n,m,u,sigma):
    N=n-1
    return u*(1+N//4+sigma)+(u-100)*C(N-m)


@cache
def initial(n,m,u,aligned):
    N=n-1
    a=[0]+[cost(N//b,m,u,aligned,51 if n<=51 else WIDTH[u]) for b in range(1,N//2+1)]
    return sum(a)-goal(n,m,u,0),[u*f(m,1+N//b)-a[b] if b else 0 for b in range(len(a))]


def easy(n,m,u,aligned,M,sigma):
    ds,corr=blockers(n,m,M)
    raw,diff=initial(n,m,u,aligned)
    return raw+corr+sum(diff[b] for b in ds)<u*sigma


def upper(n,m):
    if 2*m<n+3:
        return n-1
    return min(n-1,max(2*(n-2)//(2*m-n-1),(n-2)*(n-m)//(m-2)))


def wide():
    counts=Counter()
    for n in range(52,300):
        assert regular(n)+3*(n-1)<=target(n)
        N=n-1
        for m in range(3,(3*n-1)//4+1):
            sigma=max(0,min(N-N//4-upper(n,m),m-(n+1)//2-2))
            if regular(n)<=N//4+C(N-m)+sigma:
                counts[0]+=1
                continue
            t=N//(m-1)
            assert t<=28
            for aligned in (True,False):
                if not aligned and t<2:
                    continue
                for u in WIDTH:
                    if u!=105 and N>WIDTH[u]:
                        continue
                    if aligned and initial(n,m,u,aligned)[0]>=u*sigma:
                        continue
                    if all(easy(n,m,u,aligned,M,sigma) for M in families(t)):
                        counts[u]+=1
                        break
                else:
                    raise AssertionError((n,m,aligned))
    print("Preliminary 52..299",sorted(counts.items()))



# Size-dependent refinements for the smaller boards.
@cache
def residues(d,M):
    g=d
    for q in M:
        if d%q==0:
            p=next(v for v in PRIMES if q%v==0)
            while g%q==0:
                g//=p
    return tuple(z for z in range(1,d) if gcd(z,d)==g)


def unaligned(n,R,m,M,d,pivot,x,y):
    L=n-1-R
    best=0
    for z in residues(d,M):
        if x and (x%d!=z or y%d!=z):
            continue
        l,r=(L+z)//d,(R-z)//d
        if pivot is None:
            count=f(m,l+r+1)
        else:
            a=(pivot-z)//d
            b=(max(pivot,y)-z+d-1)//d
            count=sum(max(0,r-max(i+m-1,b)+1) for i in range(-l,a+1))
        best=max(best,count)
    return best


@lru_cache(maxsize=2048)
def refined_windows(l,r,g,u):
    out=[]
    for p in range(1,g+1):
        row=[-10**9]*(r+1)
        for q,a,b,val in windows(l,r,p,g,u):
            row[q]=max(row[q],val)
        out.extend((p,q,row[q]) for q in range(g,r+1))
    return out


@lru_cache(maxsize=65536)
def unit(l,r,limit,g,m,residual,u,last):
    if g>r:
        return 0
    assert 0<=limit<=g
    result=max(0,max(through(l,r,g,u)))
    if r<m or limit==0:
        return result
    for i,j,val in refined_windows(l,r,g,u):
        if i>limit or j<max(m,last) or r-i+1<m or val<=result:
            continue
        for a in range(j-m+2,i+1):
            for b in range(j,a+m-1):
                t=gcd(a-1,b+1)
                allowed=t==1 or any(t%q==0 for q in residual) or (a,b)==(3,5)
                val-=u-100*int(allowed)
        result=max(result,val)
    return result


@cache
def residual_moduli(d,M):
    return tuple(q//gcd(q,d) for q in M)


@lru_cache(maxsize=8192)
def refined(n,m,R,M,pivot,u,g,y):
    N=n-1
    L=N-R
    ds,part=blockers(n,m,M,R)
    for d in range(1,N//2+1):
        if d in ds:
            continue
        if pivot is None:
            part+=idle(L//d,R//d,u)
        else:
            residual=residual_moduli(d,M)
            limit=0 if g%d else pivot//d
            part+=unit(L//d,R//d,limit,(pivot+d-1)//d,m,residual,u,y//d)
    return part


def fits(n,m,R,M,pivot,sigma,x=0,y=0):
    ds,_=blockers(n,m,M,R)
    required=pivot if pivot is not None or not x else x
    V={d:unaligned(n,R,m,M,d,required,x,y) for d in ds}
    if any(not V[q] for q in M):
        return True
    return any(u*sum(V.values())+refined(n,m,R,M,pivot,u,gcd(x,y),y)<goal(n,m,u,sigma)
               for u in U_SMALL)


@cache
def exc(g):
    total=0
    for d in range(2,g+1):
        if g%d==0:
            w=sum(d%p==0 for p in PRIMES)
            total+=2*w+int(w>=2)
    return total


def triangle(n):
    """A triangle of pairs, with vertices in zero-based coordinates."""
    if regular(n)+3*(n-1)<=target(n):
        return 0
    needed=target(n)-3*(n-1)
    tests=0
    for x,y,z in combinations(range(n),3):
        if x+z>n-1:
            continue
        total=0
        for d in range(1,(n+1)//2):
            def both(i,j):
                return (i//d+1)*((n-1-j)//d+1)-int(j-i==d)
            hits=[both(i,j) for i,j in ((x,y),(y,z),(x,z)) if (j-i)%d==0]
            if hits:
                value=sum(hits)-2*hits[2] if len(hits)==3 else hits[0]
                total+=min(value,f(3,1+(n-1)//d))
        if total<=needed:
            continue
        i,j=min(((x,y),(y,z)),key=lambda t:t[1]-t[0])
        count=sum(1 for left in range(4) for right in range(4-left)
                  if left<=i and j<n-right)
        assert min(count,n-5-exc(j-i))>=total-needed,(n,x,y,z)
        tests+=1
    return tests


@cache
def saving(n,m,g,edge):
    """One common lower bound on sigma for the possible leaf counts."""
    top=upper(n,m)
    if edge:
        assert n==23 and m==13
        top=min(top,16)
    if g==0:
        return n-1-top
    result=n
    for s in range(2,min(m,1+g//2)+1):
        nearest=max(exc(j) for j in range(2,g//(s-1)+1))
        U=min(top,n-1-m+min(nearest,exc(g)))
        result=min(result,n-s-U)
    return max(1,result)


def outstanding(n,m,aligned,sigma,leaf):
    N=n-1
    if regular(n)<=C(N-m)+N//4+sigma:
        return
    for M in [()]+families(N//(m-1)):
        if not M and not aligned:
            continue
        if leaf and prod(M)>N:
            continue
        if any(easy(n,m,u,aligned,M,sigma) for u in U_SMALL):
            continue
        for R in range(m if aligned else (N+1)//2,n):
            for pivot in range(1,R-m+2) if aligned else [None]:
                if not fits(n,m,R,M,pivot,sigma):
                    yield R,M,pivot


def narrow():
    stats=Counter()
    for n in range(22,52):
        stats['triangle']+=triangle(n)
        if n%5==0:
            print("Checking through size",n,file=__import__("sys").stderr,flush=True)
        for m in range(3,(3*n-1)//4+1):
            stats['sizes']+=1
            high=m>1+n//2
            # Two or more leaves. An unaligned avoider cannot have size > ceil(n/2).
            for aligned in ((True,) if high else (True,False)):
                for R,M,pivot in outstanding(n,m,aligned,1,True):
                    edge=(n,m,R)==(23,13,22)
                    g=prod(M)
                    for x in range(pivot if aligned else R+1-n,R):
                        if x==0:
                            continue
                        for y in range(x+g,R+1,g):
                            if y==0 or y-x<2:
                                continue
                            stats['leaves']+=1
                            sig=saving(n,m,y-x,edge)
                            assert fits(n,m,R,M,pivot,sig,x,y),(n,m,R,M,pivot,x,y)
            if high:
                # At most one pair and a large avoidance minimum.
                for R,M,pivot in outstanding(n,m,True,saving(n,m,0,False),False):
                    assert fits(n,m,R,M,pivot,saving(n,m,0,(n,m,R)==(23,13,22)))
    print("Preliminary 22..51",sorted(stats.items()))


EPS={
    22:{4:10,5:8,6:4,7:4,8:1,9:2,12:1}, 23:{4:10,5:8,6:4,7:4,8:3,9:2,10:1,11:1,12:2},
    24:{4:5,5:3,13:1}, 25:{4:11,5:9,6:3,7:3,11:1,13:1}, 26:{4:7,5:5}, 27:{4:5,5:3},
    29:{4:1,13:1}, 31:{4:5,5:3}
}


def few():
    tests=0
    for n in range(22,52):
        for m in range(4,n//2+2):
            tests+=1
            for aligned in (True,False):
                e=EPS.get(n,{}).get(m,0)
                for R,M,pivot in outstanding(n,m,aligned,e,False):
                    raise AssertionError((n,m,e,R,M,pivot))
    print("Lower bounds on U",tests,"pairs of sizes")
    assert tests==480


if __name__=="__main__":
    narrow()
    few()
    wide()

