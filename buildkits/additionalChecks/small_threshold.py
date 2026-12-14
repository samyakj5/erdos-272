"""Small threshold comparisons in the chapter on large avoidance sizes.

Run with Python 3.11 or later and assertions enabled.
The script regenerates the relevant shape tables and then checks the
fixed-pair and additional avoidance comparisons. The proof uses the
local price, incidence, separator and intersection lemmas of the chapter.
"""
from collections import Counter
from fractions import Fraction
from functools import cache, lru_cache
from itertools import combinations
from math import comb, gcd, isqrt, lcm
from types import SimpleNamespace

if not __debug__:
    raise RuntimeError("Assertions are required")

P=(2,3,5,7,11,13,17,19,23,29,31)


# pairs/shortboard.py

def m(n):return max(0,(n+1)**2//4-3)

@cache
def M(n):return sum(m(1+(n-1)//d) for d in range(1,(n-1)//2+1))

def goal(n):return comb(n,2)+(n-1)//4


# pairs/tworoot.py

def bnd(n,d):
    return (n-1)//d+1

def width(A):
    return isqrt(4*A+11) if A else 0

def eligible(n,D,W):
    """Upper bound on the number of labels with W uncovered partners."""
    if W>=n:return 0
    O=n-width(m(n)-D)
    if W<=O:return n
    lo,hi=O,n
    while lo<hi:
        e=(lo+hi+1)//2
        s=(2*W+e-n-1)//2
        F=10**16
        for o in (0,O,2*W-e,s,s+1):
            if 0<=o<=O:
                x=e-o
                t=W-o
                F=min(F,2*(n+1)*o-o*o+4*t*x-min(x*x,4*t*t))
        if F<=4*D+1:lo=e
        else:hi=e-1
    return lo

def missing(w,z):
    a=(isqrt(1+8*z)-1)//2
    return z*(w-2-a)+comb(a+2,3)

@cache
def pool(x):
    return sum(comb(bnd(x,p),3) for p in P)

@cache
def virtual(n):
    return pool(n)-sum(comb(bnd(n,p*q),3) for p,q in combinations(P,2))


# structure/crosscuts.py

def separator(n,A,d):
 if 4*d>n+1 or A<=2*d*(n+1-2*d):return n
 q=A-d*(n+1)+d*d
 assert q>0
 return min(n,n+1-2*d-isqrt(4*q-1))


# structure/slotgraph.py

@cache
def edges(n,L):
    ret=[]
    for d in range(1,(n-1)//(L-1)+1):
        for e in range(d+1,(n-1)//(L-1)+1):
            g=gcd(d,e);D=d//g;E=e//g;T=bnd(n,g);s=d*E
            # u,v possible multiplicities. Skip if disjoint groups of cores fit.
            def possible(u,v,a):
                spanD=1+(L-1)*D;spanE=1+(L-1)*E
                sepD=(L-2)*D;sepE=(L-2)*E
                U=T-spanD+1;V=T-spanE+1
                if spanD+(u-1)*sepD+spanE+(v-1)*sepE<=T:return True
                allowed=[]
                for diff in range(1-U,V):
                    # Number of common positions of the length L prefixes
                    r=sum(diff<=j*D<=diff+spanE-1 and (j*D-diff)%E==0 for j in range(L))
                    allowed.append(r<=a)
                mask=sum(int(x)<<i for i,x in enumerate(allowed))
                windows=[(mask>>(U-1-k))&((1<<V)-1) for k in range(U)]
                for i in range(U-(u-1)*sepD):
                    for j in ([i] if u==1 else range(i+sepD,U,D)):
                        b=windows[i]&windows[j]
                        if not b:continue
                        if v==1:return True
                        for gap in range(sepE,V,E):
                            if b&(b>>gap):return True
                return False
            for u in range(1,min(2,(bnd(n,d)-2)//(L-2))+1):
                for v in range(1,min(2,(bnd(n,e)-2)//(L-2))+1):
                    if possible(u,v,1):continue
                    val=5 if g>1 else 0
                    if D>1:val+=bnd(n,s)
                    if g%2==0 and D%2==1 and E%2==1 and possible(u,v,2):
                        val+=max(0,bnd(n,s//2)-2)
                    ret.append(((d,u),(e,v),val))
    return ret


# algebra/two.py

def ceilroot(a):
 return 1+isqrt(a-1) if a else 0


# algebra/lower.py

def active(j,o,z,M):
    """Number of possible labels from actual uncovered edges."""
    t=j-o
    if t<=0:return M
    if t*t<=z:return min(M,o+t+z//t)
    return min(M,o+2*t-ceilroot(4*(t*t-z)))


# algebra/tiny.py

@cache
def slot_parameters(M,N,L):
    ret=[]
    for d in range(1,(M-1)//(L-1)+1):
        b=S.bnd(M,d)
        v=b//(L-1)
        j=(b-1)//(L-1)
        a=min(2,v)
        W=L-1 if d==1 else min((L-3)*d+1,max((L-4)*d+2,N+1-(L-1)*d))
        W2=d*(2*L-6)+2
        ret.append((d,v,j,a,W,W2))
    return ret

@lru_cache(50000)
def tinyslots(M,N,L,H,A,o,z,w,mid,side):
    E={}
    fee=0
    cap={}
    sep={}
    for d,v,j,a,W,W2 in slot_parameters(M,N,L):
        s=sep[d]=M-w+separator(w,A,d)
        q=E[d,1]=min(active(W,o,z,M),S.eligible(M,S.m(M)-A,W))
        cap[d,1]=min(s,q)
        if (S.bnd(M,d)-2)//(L-2)>=2:
            q=E[d,2]=min(active(W2,o,z,M),S.eligible(M,S.m(M)-A,W2))
            cap[d,2]=min(s,q) if a==2 else 0
        # Any eligible label misses central interval if cut holds
        if mid<side and W>o+z//(side-mid):
            j=min(j,2+(2*mid//d)//(L-1))
            v=min(v,2+(2*mid//d+1)//(L-2))
        C=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
        if d==1:fee+=C
        else:
            hub=C+max(0,v-a)
            few=2*a+max(0,v-a)
            leaves=min(H,d-1)
            many=v+(leaves-1)*j if leaves>=2 else 0
            fee+=max(hub+max(few,many),3*v)
    given=[]
    for a,b,c in edges(M,L):
        val=cap[a]+cap[b]-min(sep[b[0]],max(E[a],E[b]))-c
        if val>0:given.append((val,a,b))
    total=fee+sum(cap.values())
    used=set()
    for val,a,b in sorted(given,reverse=True):
        if a not in used and b not in used:
            used.update((a,b))
            total-=val
    return total


# algebra/shortfee.py

def divisors(g,k):
    return [u for u in range(2,k-2)if not g%u]

def omega(u):
    n=0
    for p in range(2,u+1):
        if u%p:continue
        n+=1
        while u%p==0:u//=p
    return n

def extras(g,k):
    D=divisors(g,k)
    cost=sum(1 for a,b in combinations(D,2)if b%a and a+b-gcd(a,b)+1<k)
    return cost+2*sum(omega(u)for u in D)

def choices(n,k,x,g):
    for u in range(1,k-1):
        if g%u or u==g:continue
        d=g//u
        for t in range(max(u+1,3),k):
            for l in range(t-u):
                if x-l*d>=1 and x+(t-1-l)*d<=n:
                    yield tuple(x+j*d for j in range(-l,t-l)if j!=0 and j!=u)

def free(rows):
    A={}
    def augment(i,seen):
        for j in rows[i]:
            if j in seen:continue
            seen.add(j)
            if j not in A or augment(A[j],seen):
                A[j]=i;return True
        return False
    for i in range(len(rows)):augment(i,set())
    assert len(set(A.values()))==len(A) and all(j in rows[i] for j,i in A.items())
    return len(rows)-len(A)

@cache
def reserve(n,k):
    assert 4<=k<=10
    best=0
    for g in range(1,n):
        e=extras(g,k)
        for x in range(1,(n+1-g)//2+1):
            rows=list(choices(n,k,x,g))
            if len(rows)+e>best:best=max(best,free(rows)+e)
    return n-1+best


# algebra/tariff.py

@cache
def shortcost(b,L):
    return sum(min(i,b-i+1) for i in range(3,min(L,b+1)))

@cache
def longcost(b,L):
    return S.m(b)-shortcost(b,L)

@lru_cache(80000)
def primegrid(b,L,q,r):
    def charge(w):
        result=q*(S.m(b)-S.m(w))-comb(b,3)+comb(w,3)-comb(max(0,w-q),3)
        result+=sum((q-i+2)*min(i,w-i+1)for i in range(3,min(L,w+1)))
        x=longcost(w,L)-longcost(b,L)+r
        for i in range(w,L-1,-1):
            if x<=0:break
            v=min(i,w-i+1,x)
            result+=max(0,q-i+2)*v
            x-=v
        return result
    return min(charge(w)for w in range(b+1))

@cache
def baseprice(n,L,q):
    return q*(S.goal(n)-S.M(n))+sum(primegrid(S.bnd(n,d),L,q,0)if d in S.P else q*shortcost(S.bnd(n,d),L)
                        for d in range(2,(n-1)//2+1))


# algebra/thread31.py

def private(X):
    X=set(X)
    return sum(any(h not in X for h in range(a+g,c,g)) for a,b,c in combinations(sorted(X),3)for g in [gcd(c-a,b-a)])

def norm(P):
    D=lcm(*(getattr(x,'denominator',1)for x in P))
    a=min(P);Q=tuple(sorted(int((x-a)*D) for x in P))
    assert gcd(*Q)==1
    assert private(Q)>0
    return Q

@cache
def prog(v):
    if not v:return False
    a=v&-v
    v-=a
    if not v:return True
    b=v&-v
    d=(b//a).bit_length()-1
    while v:
        if v&b==0:return False
        v-=b;b<<=d
    return True


# algebra/gridpaper.py

def audit(L,f,price=0,dbg=False):
    U=lcm(*range(1,L))
    P=frozenset(U*i for i in range(1,L+1))
    @cache
    def step(a,b,c):
        g=gcd(a-b,a-c)
        left=min(a,b,c);right=max(a,b,c)
        if (right-left)//g>=L:return None
        A=frozenset(range(left,right+1,g))-P
        if len(A)>f or 0 in A or (L+1)*U in A:return None
        return A
    def extend(a,b,dim):
        for h in range(1,dim):
            if (a-b)%h:continue
            g=(b-a)//h
            for j in range(h-dim+1,dim):
                if j!=0 and j!=h:yield a+g*j
    cells={}
    for a,b in combinations(P,2):
        for y in extend(a,b,L):
            if y in P:continue
            H=step(a,b,y)
            if H:cells.setdefault(H,set()).add((a,b,y))
    parts={frozenset()}
    for H in cells:
        parts.update([S|H for S in parts if len(S|H)<=f])
    ext=Counter(len(Y)for Y in parts)
    @cache
    def useful(y):
        out={}
        dim=min(L,f+1)
        M=lcm(*range(1,dim))
        for i in P:
            for z in set(extend(M*y,M*i,dim)):
                if z%M==0 and z//M in P:continue
                g=gcd(M*y-z,M*i-z)
                left=min(M*y,z,M*i);right=max(M*y,z,M*i)
                W=frozenset(range(left,right+1,g))
                if len(W)>dim or any(M*h in W for h in P if h!=i):continue
                if 0 in W or M*(L+1)*U in W:continue
                out.setdefault(z,[]).append(W)
        return M,out
    def counts(Y):
        candidates=Counter()
        for y in Y:
            M,v=useful(y)
            J={M*j for j in Y}
            for z,ws in v.items():
                if z in J:continue
                candidates[z]+=sum(len(w-J)-1<=f-len(Y)for w in ws)
        return candidates
    def overlong(W):
        return any(all(a+i*(b-a) in W for i in range(2,L+1)) for a,b in combinations(sorted(W),2))
    def true_bill(X):
        def private(a,b,c):
            g=gcd(b-a,c-b)
            return any(x not in X for x in range(a+g,c,g))
        return sum(private(a,b,c)for a,b,c in combinations(sorted(X),3))
    def inactive(r):
        return min(sum(max(0,L-2-j+i+int(j==i+1))for i,j in combinations(q,2) if j-i<=2)
                   for q in combinations(range(f),r))
    def exceptional(X,Q):
        if Q>=price:return
        unit=lcm(*range(1,min(L,f+1)))*U
        from fractions import Fraction
        Y=tuple(sorted(Fraction(x,unit) for x in X if x%unit!=0 or not 1<=x//unit<=L))
        mirror=tuple(sorted(L+1-x for x in Y))
        which=min(Y,mirror)
        cases.add((Q,which))
    cases=set();trials=0
    M=lcm(*range(1,min(L,f+1)))
    for Y in parts:
        m=len(Y);r=f-m
        bill=f*comb(L,2)-sum(len(v)for H,v in cells.items()if H<=Y)
        for y,z in combinations(Y,2):
            for i in P:
                h=step(y,z,i)
                if h is None or len(h|Y)>f:bill+=1
        for y,z,i in combinations(Y,3):
            h=step(y,z,i)
            if h is None or len(h|Y)>f:bill+=1
        bill+=inactive(r)
        if bill>=price or overlong(P|Y):continue
        C=counts(Y) if r else Counter()
        top=sorted(C.values(),reverse=True)
        bill+=r*m*L
        if bill-sum(top[:r])>=price:continue
        if r:
            assert bill-sum(top[:r-1])>=price
        for Z in combinations(C,r):
            if bill-sum(C[t]for t in Z)>=price:continue
            X=frozenset(M*t for t in P|Y)|frozenset(Z)
            assert len(X)==L+f
            if overlong(X):continue
            trials+=1
            exceptional(X,true_bill(X))
    print('Size',L+f,'core',L,'supports',len(parts),'completions checked',trials,len(cases),flush=True)
    return sorted(cases)


# algebra/fabric2.py

@cache
def data():
    cases={}
    def insert(K,L,V,p,q):
        P=norm(V)
        assert private(P)==p
        for Q in (P,tuple(P[-1]-x for x in reversed(P))):
            key=K,L,Q
            assert key not in cases or cases[key]==q-p
            cases[key]=q-p
    for K,L,q in [(7,4,21),(7,5,21),(8,6,32),(8,5,32),(9,7,42)]:
        for p,Y in audit(L,K-L,q):
            insert(K,L,tuple(range(1,L+1))+tuple(Y),p,q)
    for L,p in ((6,15),(7,21),(8,28),(9,28),(10,28)):
        for y in tuple(-a for a in range(1,L))+tuple(Fraction(2*a+1,2) for a in range(1,L)):
            X=tuple(range(1,L+1))+(y,)
            r=private(norm(X))
            if r<p:insert(L+1,L,X,r,p)
    for L,q in [(8,42),(9,42)]:assert not audit(L,2,q)
    return cases

def bag(k,j):
    C={}
    for (K,L,Q),v in data().items():
        if K<k:continue
        if K>=9 and j<9:continue
        # For identical primitive shapes the cheaper rate is always valid if multiple AP decompositions arise.
        C[Q]=max(C.get(Q,0),v)
    return C

def bits(mask):
    while mask:
        p=mask&-mask;mask-=p;yield p.bit_length()-1

def pack(C,exact=False):
    P=sorted(((sum(1<<x for x in Q),v,Q[-1])for Q,v in C.items()),reverse=True)
    L=max(w for A,v,w in P)
    # Place the earliest starting member at zero. Later members have start at most L.
    rows=[(X<<s,v,s+w,i,s)for i,(X,v,w)in enumerate(P)for s in range(L+1)]
    order=sorted(range(len(rows)),key=lambda i:rows[i][1],reverse=True)
    adj={}
    def graph(i):
        if i in adj:return adj[i]
        X=rows[i][0]
        v=sum(1<<j for j,(Y,p,h,u,s) in enumerate(rows)if i!=j and prog(X&Y))
        adj[i]=v;return v
    @cache
    def greedy(mask):
        colors=[];v=0
        for i in sorted(bits(mask),key=lambda j:rows[j][1],reverse=True):
            for t,color in enumerate(colors):
                if (color>>i)&1==0:
                    colors[t]=color|graph(i);break
            else:
                colors.append(graph(i));v+=rows[i][1]
        return v
    def search(mask,weight,best):
        if not mask:return max(weight,best)
        if greedy(mask)+weight<=best:return best
        if not exact:return max(best,weight+greedy(mask))
        for i in sorted(bits(mask),key=lambda j:rows[j][1],reverse=True):
            mask^=1<<i
            best=search(mask&graph(i),weight+rows[i][1],best)
            if weight+greedy(mask)<=best:break
        return best
    bounds=[0]
    for b in range(1,2*L+2):
        full=sum(1<<j for j,(Y,p,h,u,s) in enumerate(rows)if h<b)
        best=bounds[-1]
        for i in range(0,len(rows),L+1):
            if rows[i][2]>=b:continue
            full^=1<<i
            mask=full&graph(i)
            best=search(mask,rows[i][1],best)
        bounds.append(best)
    greedy.cache_clear()
    return bounds

def price(n,res):
    return sum(res[min((n-1)//g+1,len(res)-1)]for g in range(1,n))


# algebra/figaudit.py

def charges(K):
    assert K in (5,6)
    L=K-1
    fee={}
    def record(V,q):
        P=norm(V)
        loss=q-private(P)
        if loss>0:
            for Q in (P,tuple(P[-1]-x for x in reversed(P))):
                fee[Q]=max(fee.get(Q,0),loss)
    for y in tuple(-a for a in range(1,L))+tuple(Fraction(2*a+1,2) for a in range(1,L)):
        record(tuple(range(1,L+1))+(y,),comb(L,2))
    L=K-2
    q=7 if K==5 else 14
    for p,Y in audit(L,2,q):
        assert p>=(7 if K==5 else 11)
        record(tuple(range(1,L+1))+tuple(Y),q)
    return fee


# algebra/check60/shapes.py

@cache
def supplied():
    rows=[]
    for k in (5,6):
        for Y,a in charges(k).items():
            cost=private(Y)+a
            rows.append((k,int(cost==comb(k-1,2)),Y,private(Y)))
    for (k,l,Y),delta in data().items():
        rows.append((k,int(k==l+1),Y,private(Y)))
    return tuple(rows)

def caps(k,u,q):
    loss={}
    for i,f,Y,v in supplied():
        if i<k:continue
        amount=(u if f else q)-v
        if amount>0:loss[Y]=max(loss.get(Y,0),amount)
    return pack(loss)if loss else [0]


# algebra/check60/threshold.py

@cache
def rules(n,k):
    R=reserve(n,k)
    tbl=[]
    for g in range(1,n):
        F=sum(max(0,min(i-g//d,1+(n-1)//d-i+1))
             for d in range(2,g+1)if not g%d for i in range(3,k))
        C=min(R,n-1+F)
        tbl.append((g,C,F))
    return tuple(tbl)

def shortcap(n,k,q,w,A):
    m=S.m(w)
    base=sum(min(i,w-i+1)for i in range(3,min(k,w+1)))
    best=0
    for g,C,F in rules(n,k):
        upper=m-base+sum(max(0,min(i-g,w-i+1)) for i in range(3,k))
        if A>upper:continue
        best=max(best,q*C-max(0,C-1-F))
    return best

@cache
def entry(n,k,u,q):
    table=TABLES[k,u,q]
    fee=sum(table[min(len(table)-1,(n-1)//g+1)] for g in range(1,n))
    assert S.goal(n)+2==comb(n,2)+(n+3)//4+1
    return tariff.baseprice(n,k,q)+2*q-fee

def value(n,k,u,q,w,A):
    # Use this as a lower bound on the margin on A through A+j after subtracting q*j.
    W=tinyslots(n,n,k-1,n,A,n-w,S.m(w)-A,w,10**9,0) if q>u else 0
    B=comb(w,3)-missing(w,S.m(w)-A)
    hit=B+max(0,virtual(n)-min(pool(w),7*B//40))
    return entry(n,k,u,q)+q*(S.m(n)-A)-comb(n,3)+hit-(q-u)*W-shortcap(n,k,q,w,A)

def verify(n,k,dbg=False):
    chk=0
    for w in [0,*range(3,n+1)]:
        A=int(w>0)
        while A<=S.m(w):
            chk+=1
            # Any one of the prices may be used. The best certified advance suffices.
            step=0
            for K,u,q in TABLES:
                if K!=k:continue
                r=value(n,k,u,q,w,A)
                step=max(step,(r+q-1)//q)
            if not step:return chk,(w,A)
            A+=step
    return chk,None


# algebra/check42/primaryplain.py

@cache
def primes(g):
    return tuple(x for x in range(2,g+1) if g%x==0 and all(x%d for d in range(2,x)))

@cache
def ideals(g):
    divisors=[d for d in range(2,g+1) if g%d==0]
    def extend(i,D):
        if i==len(divisors):
            b=sum(i not in D and len(primes(i))>=2 and all(i//p in D for p in primes(i)) for i in divisors)
            mul=[(h,sum(u%h==0 and u//h in primes(u) for u in D))for h in D]
            yield b,sum(sum(gcd(i,v)==1 for v in range(1,i+1))for i in D if i>1),tuple((h,m)for h,m in mul if m)
            return
        u=divisors[i]
        yield from extend(i+1,D)
        if all(u//p in D for p in primes(u)):yield from extend(i+1,D|{u})
    return list(extend(0,{1}))

def gap_fee(n,g):
    def F(h,a):return sum(gcd(i,h)==1 for i in range(1,a+1))
    def excess(h,m):
        z=min(4,(n-1-g)*h//g)
        return m*z-min(F(h,a)+F(h,z-a) for a in range(3) if 0<=z-a<=2)
    return max(2*b-phi+sum(excess(*v)for v in grp) for b,phi,grp in ideals(g))

@cache
def rootprice(n):
    fees=[0]+[gap_fee(n,g) for g in range(1,n)]
    return max(((n-1)*(n-2)+sum(fees[abs(i-j)] for j in range(n)))//6 for i in range(n))


# algebra/check42/primary.py

def scores(n,h,w,A):
    k=7
    W=tinyslots(n,n,k-1,n,A,n-w,S.m(w)-A,w,10**9,0)
    B=comb(w,3)-missing(w,S.m(w)-A)
    hit=B+max(0,virtual(n)-min(pool(w),7*B//40))
    for q in (32,42):
        if q==42 and h<9:continue
        cost=tariff.baseprice(n,k,q)+2*q+q*(S.m(n)-A)-comb(n,3)+hit-shortcap(n,k,q,w,A)-fee(n,k)
        R=rootprice(n)
        k1=min(W,R)
        charge=((q-21)*R+(q-9)*k1)//2+(W-k1)*(q-21 if q==32 else q-28)
        yield q,cost-charge,cost,R,W

def verify_extra(n,h):
    chk=0
    for w in [0,*range(3,n+1)]:
        A=int(w>0)
        while A<=S.m(w):
            chk+=1
            prices=list(scores(n,h,w,A))
            step=max((r+q-1)//q for q,r,*_ in prices)
            if step<=0:return chk,(w,A,prices)
            A+=step
    return chk,None


# Bind the scalar helpers used in the original modules.
S=SimpleNamespace(m=m,M=M,goal=goal,bnd=bnd,eligible=eligible,P=P)
tariff=SimpleNamespace(baseprice=baseprice)

TABLES={}
BOOK={}
@cache
def fee(n,k):
    return price(n,BOOK[k])

# Expected tables are compared only after the shape enumeration.
EXPECTED_TABLES={
    (6, 10, 14): [0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 18, 24, 31, 39, 48, 54, 59, 66, 68, 70, 70, 72, 73, 73, 73, 73],
    (6, 10, 10): [0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 16, 21, 28, 33, 36, 41, 43, 46],
    (6, 8, 14): [0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 9, 16, 23, 28, 32, 35, 38, 44, 44, 47, 47, 47, 48, 48, 48, 48],
    (6, 8, 8): [0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 8, 8, 10, 12],
    (7, 15, 21): [0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 15, 23, 30, 40, 51, 58, 68, 76, 80, 88, 92, 98, 106, 109, 111, 111],
    (7, 15, 15): [0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 16, 22, 26, 32, 38, 42, 45, 50, 53, 55, 58],
    (7, 13, 21): [0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 14, 17, 21, 29, 37, 47, 53, 61, 72, 75, 77, 86, 87, 88, 88, 89],
    (7, 13, 13): [0, 0, 0, 0, 0, 0, 0, 0, 2, 4, 6, 8, 8, 8, 10, 12, 12, 13, 13, 13, 13, 13],
    (8, 21, 32): [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14, 21, 29, 35, 44, 54, 67, 80, 92, 103, 116, 128, 132, 138, 146, 154, 156, 158, 158, 159, 159, 159, 161, 161],
    (8, 21, 21): [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14, 21, 28, 34, 38, 47, 61, 71, 78, 87, 92, 97, 101, 104, 105, 109],
    (8, 19, 32): [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 11, 16, 24, 29, 36, 41, 52, 59, 75, 75, 88, 96, 102, 111, 120, 120, 127, 129, 134, 135, 137, 137, 137, 137],
    (8, 19, 19): [0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 10, 15, 20, 22, 24, 26, 33, 38, 40, 42, 42, 42, 43, 43, 43, 43],
    (9, 28, 42): [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 20, 30, 41, 50, 59, 71, 80, 102, 110, 128, 142, 159, 170, 181, 184, 201, 207, 207, 211, 212, 212, 212, 212],
    (9, 28, 28): [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18, 27, 36, 43, 48, 56, 62, 80, 94, 107, 113, 122, 126, 132, 143, 145, 148, 149, 151],
    (9, 26, 42): [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 18, 26, 40, 45, 54, 59, 63, 75, 85, 100, 112, 124, 137, 156, 156, 160, 167, 167, 178, 178, 178, 178, 178],
    (9, 26, 26): [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14, 21, 28, 31, 34, 37, 40, 44, 54, 58, 65, 65, 65, 66, 66, 66, 66, 66, 66],
}
EXPECTED_BOOK=[0, 0, 0, 0, 0, 0, 0, 0, 4, 12, 19, 31, 42, 56, 73, 86, 103, 117, 132, 149, 168, 182, 198, 209, 219, 233, 237, 257, 257, 257, 257, 257, 257, 257]
EXPECTED_STEPS={
    6: [24, 29, 31, 38, 45, 57, 67],
    7: [19, 20, 22, 23, 25, 26, 28, 30, 31, 34, 37, 41, 44, 48, 50, 54, 59, 61, 72, 101, 108, 115, 125, 282],
    8: [17, 19, 20, 21, 22, 23, 24, 26, 27, 29, 30, 32, 33, 35, 36, 38, 40, 42, 43, 45, 46, 48, 49, 51, 53, 58, 60, 66, 68, 71, 72, 80, 81, 85, 88, 92, 95, 111, 123, 134, 140, 146, 151, 196, 204, 226, 267, 382],
    9: [17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 28, 29, 30, 32, 33, 34, 35, 37, 38, 40, 41, 42, 44, 45, 46, 49, 49, 51, 52, 54, 55, 57, 59, 61, 63, 65, 66, 69, 70, 72, 74, 75, 76, 81, 83, 84, 90, 94, 97, 102, 104, 108, 111, 117, 120, 127, 129, 132, 136, 142, 150, 170, 175, 192, 200, 207, 213, 275, 302, 320, 358, 486, 615],
}
EXTRA_STEPS={
    8: [89, 105, 103, 114, 174, 182, 174, 292, 293],
    9: [73, 79, 78, 82, 103, 104, 102, 120, 119, 132, 135, 148, 141, 169, 215, 294, 318, 341],
}

def main():
    for k,u,q in ((6,10,14),(7,15,21),(8,21,32),(9,28,42)):
        for a,b in ((u,q),(u,u),(u-2,q),(u-2,u-2)):
            TABLES[k,a,b]=caps(k,a,b)
    assert TABLES==EXPECTED_TABLES
    BOOK[7]=pack(bag(7,9))
    assert BOOK[7]==EXPECTED_BOOK
    print("Shape tables matched",len(TABLES),len(BOOK),flush=True)

    total=0
    for k,end in ((6,24),(7,41),(8,65),(9,90)):
        assert len(EXPECTED_STEPS[k])==end-17
        for n in range(18,end+1):
            steps,remaining=verify(n,k)
            assert remaining is None,(n,k,remaining)
            assert steps==EXPECTED_STEPS[k][n-18],(n,k,steps)
            total+=steps
    assert total==12997
    print("Fixed-pair iterations",total,flush=True)
    for h,end,expected in ((8,50,1526),(9,59,2753)):
        total=0
        assert len(EXTRA_STEPS[h])==end-41
        for n in range(42,end+1):
            steps,remaining=verify_extra(n,h)
            assert remaining is None,(n,h,remaining)
            assert steps==EXTRA_STEPS[h][n-42],(n,h,steps)
            total+=steps
        assert total==expected
        print("Additional avoidance threshold",h,"iterations",total,flush=True)

if __name__=="__main__":
    main()
