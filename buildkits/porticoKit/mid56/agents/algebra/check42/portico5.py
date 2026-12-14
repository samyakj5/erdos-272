"""Improved threshold-five certificate using congruences and weighted pair slots."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
from fullcastle import *
from collections import defaultdict
from itertools import product
from fabric2 import data
from thread31 import prog

EXACT={6: [0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 16, 18, 22, 26, 27, 28, 29, 30], 7: [0, 0, 0, 0, 0, 0, 0, 0, 4, 8, 12, 16, 18, 21, 24, 28, 30, 32, 35, 37, 38, 39], 8: [0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 14, 21, 28, 32, 36, 38, 44, 51, 55, 59, 61, 63, 64, 65, 66, 67], 9: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 9, 18, 27, 36, 41, 46, 48, 50, 58, 67, 73, 79, 81, 83, 85, 87, 88, 89, 90, 91], 10: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 14, 28, 42, 56, 61, 66, 71, 76, 78, 92, 106, 111, 116, 121, 126, 128, 130, 132, 134, 135, 136, 137, 138]}

@cache
def source(h):
    need=comb(h-1,2)
    T={}
    def load(Y):
        v=need-private(Y)
        if v>0:T[Y]=v
    if h==6:
        for Y in charges(6):load(Y)
    for m,L,Y in data():
        if m>=h:load(Y)
    if h==10:
        for m in (10,11,12):
            L=m-1
            for y in tuple(-a for a in range(1,L))+tuple(Fraction(2*a+1,2)for a in range(1,L)):
                Y=norm(tuple(range(1,L+1))+(y,))
                load(Y);load(tuple(Y[-1]-x for x in reversed(Y)))
    return T
@cache
def actual(h):
    table=pack(source(h),True)
    orig=TABLES[h,comb(h-1,2),comb(h-1,2)]if h<=9 else labels10()
    assert all(x<=y for x,y in zip(table,orig))
    return table

@cache
def atlas(h):
    F=source(h)
    span=max(X[-1]for X in F)
    rows=[]
    for X,w in F.items():
        for s in range(X[-1]+1):
            mask=sum(1<<(x+span-s) for x in X)
            rows.append((w,mask,s,X[-1]-s))
    rows.sort(reverse=True)
    graph=[sum(1<<j for j,(_,m,_,_)in enumerate(rows)if i!=j and prog(mask&m))
           for i,(_,mask,_,_)in enumerate(rows)]
    @cache
    def fit(l,r,v,c):
        mask=0
        for i,(_,m,a,b)in enumerate(rows):
            if a>l or b>r or b<v:continue
            if c>=0 and (1<<c)&m:continue
            mask|=1<<i
        return mask
    @lru_cache(300000)
    def bound(mask):
        total=0
        while mask:
            i=(mask&-mask).bit_length()-1
            total+=rows[i][0]
            u=mask
            while u:
                j=(u&-u).bit_length()-1
                mask^=1<<j
                u&=~(1<<j|graph[j])
        return total
    @lru_cache(300000)
    def solve(mask):
        top=0
        while mask and bound(mask)>top:
            e=mask&-mask;i=e.bit_length()-1
            mask-=e
            top=max(top,rows[i][0]+solve(mask&graph[i]))
        return top
    def take(l,r,v,c,b):
        if max(l,r)<0 or min(l,r)<0:return 0
        C=c+span if c is not None and -span<=c<=span else -1
        m=fit(min(l,span),min(r,span),v,C)
        if not m:return 0
        return min(b,solve(m))
    return take
@cache
def cost(n,h,c,p):
    table=EXACT[h]
    take=atlas(h)
    total=0
    for g in range(1,n):
        mx=table[min(len(table)-1,width(n,g))]
        if mx==0:break
        best=0
        for j in range(g):
            w=1+(n-1-j)//g
            q=(p-j)//g
            m=take(q,w-1-q,int((p-j)%g!=0),c//g-q if c%g==j else None,mx)
            best=max(best,m)
            if best==mx:break
        total+=best
    return 3*total

@cache
def six():return charges(6)
@cache
def corners(h):
    D=set()
    for m in range(6,h):D.update(shapes(m,3))
    D.update(shapes(5,2))
    for Y in list(five())+list(six()):
        for c in Y:D.add(tuple(x-c for x in Y))
    for v in combinations([-8,-4,-2,-1,1,2,4,8],4):
        if gcd(*v)>1:continue
        Y=tuple(sorted((0,*v)))
        if not isap(Y):D.add(Y)
    vals=sorted(((Y,private(Y),tuple(missing(set(Y))))for Y in D),
                key=lambda G:(len(G[2]),G[1],G[0]))
    graph=[]
    for i,(Y,w,r)in enumerate(vals):
        graph.append(sum(1<<j for j,(Z,_,_)in enumerate(vals)if i!=j and isap(set(Y)&set(Z))))
    return vals,graph
@cache
def instances(n,c,h):
    vals,graph=corners(h)
    T=[]
    for g in range(1,n):
        G=[]
        for i,(Y,v,pairs0)in enumerate(vals):
            a=c+Y[0]*g;b=c+Y[-1]*g
            if 0<=a and b<n:
                G.append((a,b,i,v,tuple((c+g*x,c+g*y)for x,y in pairs0)))
        if G:T.append(tuple(G))
    return T
def fee(n,c,p,h,q,t,w):
    vals,graph=corners(h)
    total=0
    for G in instances(n,c,h):
        Z={}
        for a,b,i,v,pairs0 in G:
            if a<=p<=b:
                d=3*(q-v)-sum(w[x][y]for x,y in pairs0)
                if d>0:Z[i]=d
        if not Z:continue
        @cache
        def solve(mask):
            if not mask:return 0
            edge=mask&-mask
            i=edge.bit_length()-1
            return max(Z[i]+solve(graph[i]&mask),solve(mask-edge))
        total+=solve(sum(1<<i for i in Z))
        solve.cache_clear()
    return total
@cache
def wedges(n,c):
    T=[]
    for a in range(4):
        for d in range(1,n):
            P=tuple(c+(i-a)*d for i in range(4))
            if 0<=P[0] and P[-1]<n:T.append(P)
    return T
@cache
def slots(n,c):
    terms=[]
    for x,y in combinations(range(n),2):
        if x==c or y==c:continue
        d=gcd(x-c,y-c)
        l=min(c,x)//d;r=max(c,y)//d
        if r-l<=2:continue
        terms.append((x,y,d,l,r))
    return tuple(terms)
def allowed(n,c,p):
    Q=wedges(n,c)
    U=set(x for T in Q for x in T)
    V=set(x for T in Q if T[0]<=p<=T[-1] for x in T)
    Z=set(range(p,n) if c<=p else range(p+1))
    return U,V,Z
def matrix(n,c,p,t,s):
    U,V,Z=allowed(n,c,p)
    out=[[0]*n for _ in range(n)]
    for x,y,d,l,r in slots(n,c):
        out[x][y]=out[y][x]=t if x in V or y in V or (x in Z and y in U)or(y in Z and x in U)else s
    return out

@cache
def extensions(n,c,y):
    return tuple(x for x in (2*c-y,2*y-c,(c+y)//2 if (c+y)%2==0 else -1) if 0<=x<n)
def endpoint_fee(n,c,y,p,q,s,T,W=None):
    # Every x distinct from c,y and the extensions is a mark.
    # A non-AP row of size four which uses two marks has v>=2 and r>=2.
    # A size four AP using two marks is given cost 3q/2 per mark.
    # The values below are in sixths.
    extra=extensions(n,c,y)
    M=n-2-len(extra)
    v=6*q*int(min(c,y)<=p<=max(c,y))
    def endpoint(X):
        if not min(X)<=p<=max(X):return 0
        D=private(X)
        R=sum(W[c+x][c+z] if W else s for x,z in missing({x-c for x in X}))
        return 2*max(0,3*(q-D)-R)
    for x in extra:
        v+=6*q*int(min(c,y,x)<=p<=max(c,y,x))
    for x,z in combinations(extra,2):v+=endpoint((c,y,x,z))
    save=[]
    for x in range(n):
        if x==c or x==y or x in extra:continue
        base=max(3*q,3*(q-2)-2*s)
        tri=2*(3*(q-1)-(W[y][x] if W else s))*int(min(c,y,x)<=p<=max(c,y,x))
        for z in extra:
            check=endpoint((c,y,x,z))
            base=max(base,check)
        save.append(max(0,tri-base))
        v+=base
    return (v+sum(sorted(save,reverse=True)[:T]))//2

@cache
def share(n,p):
    return max((Fraction(hull(j+1),p**3*(j-1)-
                     sum((p*j-s-t)%2==0 for s in range(p)for t in range(p)))
               for j in range(3,width(n,p))),default=0)
@cache
def ordinary(n,a,b):
    coef=1-alpha(n)+share(n,2)+share(n,3)
    den=coef.denominator
    cells=[]
    for l in range(n):
        W=[]
        for r in range(l+1,n):
            both=0
            if l%2==r%2==a:both+=hull((r-l)//2+1)
            if l%3==r%3==b:both+=hull((r-l)//3+1)
            if l%2==r%2==a and l%3==r%3==b:both-=hull((r-l)//6+1)
            W.append(3*(hull(r-l+1)*coef.numerator-both*den))
        cells.append(tuple(W))
    return den,tuple(cells)
def one(n,c,p,h,q,D,a,b):
    den,col=ordinary(n,a,b)
    dp=[0]*n
    for l in range(n-2,-1,-1):
        prior=dp;dp=[-10**70]*n
        top=-10**70
        for r in range(n-1,l,-1):
            if prior[r]>top:top=prior[r]
            dp[r]=top
        dp[l]=top
        cost=0
        for r,v in enumerate(col[l],l+1):
            cost-=v+den*D.get((l,r),0)
            if l<=p<=r and r-l+1>=5 and (r-l+1>=h or l<=c<=r):cost+=3*den*q
            dp[r]+=cost
    return max(dp)//den
def cell(n,c,p,h,q,d,j,D):
    b=1+(n-1-j)//d
    P=(p-j)//d;Q=(p-j+d-1)//d
    if P<0 or Q>=b:return 0
    rate=Fraction(int(d in PRIMES));unit=rate.denominator
    if c%d!=j or not D:return board(b,h,q,0,c//d if c%d==j else -1,rate,P,Q)
    col=column(b,h,q,0,c//d,rate)
    dp=[0]*b
    for l in range(b-2,-1,-1):
        prior=dp;dp=[-10**70]*b
        top=-10**70
        for r in range(b-1,l,-1):
            if prior[r]>top:top=prior[r]
            dp[r]=top
        dp[l]=top
        v0=0
        for r,(v,z)in enumerate(col[l],l+1):
            v0-=z+unit*D.get((l,r),0)
            if l<=P and r>=Q:v0+=v
            dp[r]+=v0
    return max(dp)//unit
@cache
def side(n,c,p,h,q,d,j):
    return cell(n,c,p,h,q,d,j,{})

def costs(n,c,p,h,q,w):
    D=[defaultdict(int)for _ in range(n)]
    raw=0
    for x,y,d,l,r in slots(n,c):
        z=w[x][y];raw+=z
        D[d][l,r]+=z
    F={}
    for d in range(2,(n-1)//4+1):
        for j in range(d):
            F[d,j]=cell(n,c,p,h,q,d,j,D[d]) if j==c%d else side(n,c,p,h,q,d,j)
    return D[1],raw,F
def lift(n,F,a,b):
    d=(n-1)//4
    assert d<=14
    def term(m,j):return F[m,j%m]if m<=d else 0
    res=next(j for j in range(6)if j%2==a and j%3==b)
    out=term(2,a)+term(3,b)+term(6,res)
    # Power of two components, including 12=4x3.
    out+=max(term(4,j)+term(8,j)+term(12,j)for j in range(res,24,6))
    # Nine, ten, fourteen, eleven and thirteen.
    out+=max(term(9,j)for j in range(b,9,3))
    for u in (5,7):
        out+=max(term(u,j)+term(2*u,j)for j in range(a,2*u,2))
    for u in (11,13):
        out+=max(term(u,j)for j in range(u))
    return out
def fixedbill(n,c,p,h,q,w):
    D,raw,F=costs(n,c,p,h,q,w)
    return raw+max(one(n,c,p,h,q,D,a,b)+lift(n,F,a,b)
                   for a,b in product(range(2),range(3)))

def baseline(n,h,c,p):
    q=comb(h-1,2);t=q-6
    base=3*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n))
    d=comb(n-1,2)-c//2-(n-1-c)//2-c
    return base-fees(n,h,q,t)[c]-t*d-bill(n,h,q,t,c,p)


def gain(n,h,c,p,short):
    q=comb(h-1,2);t=q-6;s=3*t//4
    assert s>0 and 4*s>=3*(q-7) and 6*s>=3*(q-6)
    W=matrix(n,c,p,t,s)
    F=fee(n,c,p,h,q,t,W)
    v=3*price(n,EXACT[h])
    base=3*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n))
    N=base-v-F-fixedbill(n,c,p,h,q,W)
    if short:
        R=reserve(n,q,s)
        if N<=R:
            R=max(endpoint_fee(n,c,y,p,q,s,n,W)for y in range(n)if y!=c)
        N-=R
    if N<=0 and h<=7:
        N+=v-cost(n,h,c,p)
    return N
def run(n,h,short):
    q=comb(h-1,2);t=q-6
    R=reserve(n,q,t) if short else 0
    prev=TABLES[h,q,q]if h<=9 else labels10()
    bonus=3*(price(n,prev)-price(n,EXACT[h]))
    count=0;worst=10**10
    for c in range((n+1)//2):
        for p in range(n):
            Z=baseline(n,h,c,p)+bonus-R
            if Z<=0:
                count+=1
                Z=gain(n,h,c,p,short)
            if Z<=0:raise AssertionError((n,h,c,p,Z))
            worst=min(worst,Z)
    return count,worst
BANDS2={6:([],[27]),7:([32,33],[35]),8:([40,41,42],[43,44]),
        9:([49,50,51,52],[53,54]),10:([59],[])}
if __name__=='__main__':
    if not __debug__ or len(sys.argv)!=1:raise ValueError('Use assertions and no arguments.')
    start=monotonic();done=0
    for h,(all_cases,min5)in BANDS2.items():
        assert actual(h)==EXACT[h]
        print('Table',h,'checked',round(monotonic()-start,2),flush=True)
        for n in all_cases+min5:
            short=n in all_cases
            a,b=run(n,h,short)
            print('PASS',n,h,'ALL'if short else'MIN5',a,b,round(monotonic()-start,2),flush=True)
            done+=1
            column.cache_clear()
            ordinary.cache_clear()
    print('CHECKED',done,round(monotonic()-start,2),flush=True)
