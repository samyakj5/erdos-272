"""Clip constraints at ordinary and virtual witnesses and counting size-12 rows."""
from age import triple,bnd
from toll import tolls
from math import comb
from functools import cache,lru_cache
INF=10**9

@cache
def ordered(n,a,b,z):
    return a*b*(2*n-2-a-b-2*z)//2+a*tolls(n,2)[b]
@cache
def actual(n,p,q,j):
    return ordered(n,j,12,0)+min(ordered(n,p-j,q-j,j),ordered(n,q-j,p-j,j))
@cache
def wing(n,p):
    return ordered(n,12-p,12-p,p)
@cache
def cost(n,p,q,j):
    return actual(n,p,q,j)+wing(n,p)+wing(n,q)
@cache
def clip(n,a):
    return max(actual(n,a,12,j) for j in range(1,a))
@cache
def fee(n):
    return (n-2+tolls(n,2)[1])//2
@cache
def num(n,p):
    return sum(n-(p-1)*i for i in range(1,(n-1)//(p-1)+1))
@cache
def limit(n,p,lo,hi):
    return max(cost(n,p,p,j) for j in range(lo,hi+1))
def colors(n,p,T):
    if T>limit(n,p,1,(p+1)//2):return 1
    if p==8 and T>limit(n,p,1,3):return 4
    return INF
def remove(n,p,T,multi=True):
    u=colors(n,p,T)
    if u==INF:return INF
    cap=fee(n) if multi else n-2
    if T>limit(n,p,0,(p+1)//2):return cap
    return u*max(cap+12*(n//p-1),(2*p-(p+1)//2-1)*(n//p))

@cache
def peak(n,l,r):
    return max(actual(n,12,12,j) for j in range(l,r+1))
@lru_cache(100000)
def descent(n,T,k):
    assert k in (10,11)
    upper=INF
    if k==11 and T>peak(n,2,10):upper=21*n
    debt=0
    for p in range(k,2,-1):
        if T<=actual(n,12,12,p):
            if p<=7:break
            debt+=remove(n,p,T,k==10)*(11 if p==11 else 21)
            if debt>=upper:break
        if p==8:upper=min(upper,debt+12*num(n,p))
        if p==7:upper=min(upper,debt+7*num(n,p))
        if p==3:upper=min(upper,debt+21*num(n,3)//16)
    return upper

@cache
def clique(L,mask):
    if L<=0:return 0
    def pick(x):
        if not x:return 0
        u=x&-x
        return max(pick(x-u),1+pick((x-u)&(mask*u)))
    return pick(mask&((1<<L)-1))
@cache
def stars(n,mask):
    return sum(clique(min(10,bnd(n,d)-9),mask)for d in range(1,(n-1)//9+1))
def groups(n,T,s):
    # A selected repeated core occupies 10 consecutive points of one residue.
    mask=1
    for j in range(1,10):
        if 8<=j<s:continue
        if T<=cost(n,10,10,j):mask|=1<<(10-j)
    return stars(n,mask)
def high(n,T,slack,s):
    r=groups(n,T,s)
    h=(n-10)//2
    apex=r*max(48,h-2+25)
    base=max(actual(n,10,10,j)for j in range(1,6))
    if T>base:
        for i in range(13,h+1):
            if (triple(1)[i][1]-99)*((T-base+1)//2)>slack:
                apex=min(apex,r*max(48,i-3+25)+fee(n))
                break
    return apex

@cache
def support_sum(n,e,p):
    # Per colour, support classes have disjoint unions of size >= p.
    B=(n-e)//p
    d=12-p
    result=0
    for b in range(1,e+1):
        u=min(b,2*(b-d))
        result+=B if u<=0 else min(B,1+2*b*(d-1)//u)
    return result

def anchor(n,T,s,e,virtual,representatives=False):
    r=1
    while r<min(9,e):
        if any(T<=actual(n,e,p,r)+wing(n,p)+(wing(n,e)if virtual else 0)for p in range(s,10 if representatives else 11)):break
        r+=1
    if r<2:return INF
    discard=fee(n)*comb(e,2)//comb(r,2)
    if virtual:discard+=fee(n)*(12-e)**2
    supports=sum(colors(n,p,T)*(support_sum(n,e,p) if representatives else e*((n-e)//p)) for p in range(s,10))
    if representatives:return discard+2*supports
    return discard+supports+3*(e-2)*groups(n,T,10)

def packing(n,T,a,slack):
    pack=(14*num(n,8)+20)//21
    worst=0
    for s in (8,9,10):
        # s=10 only requires that the exact overlaps 8,9 are absent.
        alt=high(n,T,slack,s)+min(2*sum(remove(n,p,T) for p in range(s,10)),anchor(n,T,s,a,False,True))
        alt=min(alt,anchor(n,T,s,a,False))
        if s<10:alt=min(alt,anchor(n,T,s,s,True))
        worst=max(worst,alt)
    return pack+worst
