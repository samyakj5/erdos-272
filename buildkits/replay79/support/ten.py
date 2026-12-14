"""Short proof certificate for k >= 6, h >= 10.  Run python3 -IB ten.py."""
from fractions import Fraction
from functools import cache
from itertools import combinations
from math import comb, gcd, lcm

if not __debug__:
    raise ValueError("Keep assertions enabled")

NMAX = 70
Q, T = 36, 26
PRIMES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31)

def ap(X):
    return len(X) <= 2 or max(X)-min(X) == (len(X)-1)*gcd(*(x-min(X) for x in X))

def v(X, root=False):
    def missing(a,b,c):
        return any(x not in X for x in range(a,c+1,gcd(b-a,c-a)))
    return sum(missing(a,b,c) for a,b,c in combinations(sorted(X),3)
               if not root or 0 in (a,b,c))

@cache
def phi(j):
    return sum(gcd(i,j)==1 for i in range(1,j))

def lower(m,L):
    return sum(phi(j)*sum(m-i*j for i in range(1,m) if i*j<m) for j in range(L,m))

def score(d,L,f,Y,y):
    def blocked(a,b):
        g=gcd(y-a,b-a)
        P=range(min(y,a),max(y,b)+1,g)
        return len(P)>L or -d in P or d*L in P or sum(x not in Y for x in P)>f
    return sum(blocked(a,b) for a,b in combinations(sorted(Y),2))

def supports(m,cut):
    """All primitive crooked sets of size m with v < cut."""
    out={}
    def add(X):
        if len(X)!=m or ap(X):return
        a=min(X)
        d=gcd(*(x-a for x in X))
        A=tuple(sorted((x-a)//d for x in X))
        u=v(A)
        if u<cut:out[A]=u
    for L in range(2,m):
        f=m-L
        if lower(m,L)>=cut:continue
        if f==1:
            # A remote integral extra point or a non-half-integral outsider
            # spans no core pair.  Orient an integral outsider at the left.
            assert comb(L,2)>=cut
            P=set(range(2,2*L+1,2))
            for i in range(1,L):
                for y in (-2*i,2*i+1):
                    X=P|{y}
                    add(X)
                    add({-x for x in X})
        elif (m,L)==(6,4):
            # A second four-term progression is necessary, meeting in two points.
            assert lower(m,L)+2*phi(3)>=cut
            P={0,6,12,18}
            for a,b in combinations(sorted(P),2):
                for i,j in combinations(range(4),2):
                    assert (b-a)%(j-i)==0
                    d=(b-a)//(j-i)
                    add(P|{a+(u-i)*d for u in range(4)})
        elif (m,L)==(10,7):
            # Four common terms require 3*lcm(a,b) <= 6*min(a,b).
            # Distinct longest progressions have distinct steps, at most a,2a.
            assert lower(m,L)+2*phi(6)>=cut
        else:
            z=min(score(d,L,f,set(range(0,L*d,d)),y)
                  for d in range(1,(NMAX-1)//(L-1)+1)
                  for y in range((L-1)*d+1-NMAX,NMAX)
                  if y not in range(-d,(L+1)*d,d))
            print('core',m,L,z)
            assert z*f>=cut
    return out

def roots(m):
    """Crooked sets through zero with r_0 <= 3, both orientations."""
    D=lcm(*range(1,m))
    out=set()
    for f in (1,2,3):
        for u in range(1,m-f):
            a=m-f-u-1
            if a>0 and 2*f>3:continue
            P=set(range(-a*D,(u+1)*D,D))
            cand={x*j//i for x in P-{0,-D,D} for i in range(1,abs(x)//D+1)
                    for j in range(-(m-1-i),m)}
            cand={x for x in cand if abs(x)>=D}-P-{-D*(a+1),D*(u+1)}
            for others in combinations(sorted(cand),f):
                X=P|set(others)
                if v(X,True)>3:continue
                assert not ap(X)
                g=gcd(*X)
                for s in (-1,1):
                    out.add(tuple(sorted(s*x//g for x in X)))
    return out

def greedy(weights):
    """Sum of first weights in a greedy partition into incompatible classes."""
    colors=[]
    total=0
    for X in sorted(weights,key=lambda Y:(-weights[Y],Y)):
        S=set(X)
        for C in colors:
            if all(not ap(S&Y) or not (S&Y) for Y in C):
                C.append(S)
                break
        else:
            total+=weights[X]
            colors.append([S])
    return total

def exceptions():
    six=supports(6,10)
    assert len(six)==10 and not supports(7,10)
    E={}
    for m,count in ((10,22),(11,4),(12,2),(13,0)):
        U=supports(m,Q)
        assert len(U)==count
        E.update((X,4*(Q-u)) for X,u in U.items())
    F={tuple(x-c for x in X) for X in six for c in X}
    for m in range(6,10):
        F.update(roots(m))
    F={X:4*(Q-v(X))-T*v(X,True) for X in F}
    F={X:w for X,w in F.items() if w>0}
    print('exception lists',len(E),len(F))
    H=max(X[-1] for X in E)
    @cache
    def large(width):
        return greedy({tuple(x+j for x in X):w for X,w in E.items()
                       for j in range(H+1) if X[-1]+j<width})
    @cache
    def rooted(left,right):
        return greedy({X:w for X,w in F.items() if -left<=X[0] and X[-1]<=right})
    return large,rooted

def triples(n):
    return comb(n,3)-(n-1)**2//4

def cost(j):
    return j-1-int(j%2==0)

def slots(l,r,c):
    if r-l<=2 or c<l or c>r:return 0
    if c in (l,r):return phi(r-l)
    return int(gcd(c-l,r-c)==1)

def check(n,large,rooted):
    def width(d):
        return 1+(n-1)//d
    over=sum(triples(width(i*j)) for i,j in combinations(PRIMES,2))
    rate=1-sum(max((Fraction(cost(j),sum(cost(b*j-i-k) for i in range(b) for k in range(b)))
                    for j in range(3,width(b))),default=0) for b in PRIMES)
    assert 0<rate<1
    @cache
    def rows(w,c,beta):
        return [[(4*Q*beta.denominator*int(r-l>=5 and (r-l>=9 or l<=c<=r)),
                  4*beta.numerator*cost(r-l)+beta.denominator*T*slots(l,r,c))
                  for r in range(l+1,w)] for l in range(w)]
    @cache
    def grid(w,c,beta,L,R):
        if w<6 or L<0 or R>=w:return 0
        dp=[0]*w
        line=rows(w,c,beta)
        for l in range(w-2,-1,-1):
            for r in range(w-2,l,-1):
                dp[r]=max(dp[r],dp[r+1])
            dp[l]=dp[l+1]
            acc=0
            for r,(rev,charge) in enumerate(line[l],l+1):
                acc-=charge
                if l<=L and r>=R:acc+=rev
                dp[r]+=acc
        return max(dp)//beta.denominator
    def measure(b,c,p):
        beta=rate if b==1 else int(b in PRIMES)
        return max(grid(1+(n-1-j)//b,c//b if c%b==j else -1,beta,
                        (p-j)//b,(p-j+b-1)//b) for j in range(b))
    budget=4*(Q*(comb(n,2)+(n+3)//4+1)-triples(n)-over)
    wide=sum(large(width(g)) for g in range(1,n))
    best=(10**30,)
    for c in range((n+1)//2):
        base=budget-wide-T*(comb(n-1,2)-c//2-(n-1-c)//2-c)
        fixed=sum(rooted(c//g,(n-1-c)//g) for g in range(1,n))
        for p in range(n):
            bill=sum(measure(b,c,p) for b in range(1,(n-1)//5+1))
            best=min(best,(base-fixed-bill,c,p))
    room,c,p=best
    margin=room-4*Q*(n+35)
    print('board',n,'large',wide,'room',room,'margin',margin,'c',c,'p',p)
    rows.cache_clear()
    grid.cache_clear()
    return margin

if __name__=='__main__':
    fees=exceptions()
    for n in (60,61,62):
        assert check(n,*fees)>0
