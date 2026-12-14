"""Exact two-root inequalities for tworoot.md. Python 3.9+."""
import sys
from pathlib import Path
from math import gcd,comb,isqrt
from itertools import combinations
from functools import cache
sys.path.insert(0,str(Path(__file__).resolve().parent))
from shortboard import m,M,goal,triple,shifted,MAX,ceiling_sqrt
from fringe import U,prices
if not __debug__:
    raise RuntimeError("Run with assertions enabled")

P=(2,3,5,7,11,13,17,19,23,29,31)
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

def one_label(n,k,D):
    L=k-1
    total=0
    for d in range(1,(n-1)//(L-1)+1):
        B=bnd(n,d)
        v=(B-2)//(L-2)
        a=min(2,v)
        j=(B-1)//(L-1)
        excess=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
        W=L-1 if d==1 else d*(L-4)+2
        e=eligible(n,D,W)
        stars=excess
        if d>=2:
            stars+=max(2*a,a*(d-1))
            stars=max(stars,3*a)+d*(v-a)
        total+=a*e+stars
    return total

@cache
def charges(k):
    # Suffix maxima of one-label and two-label price shortfalls by gap.
    from fringe import individual,off
    L=k-1
    basic=comb(L,2)-L//2
    sole=[0]*L
    for a in range(L-2,0,-1):
        priv=sum(gcd(i,j)<=a for i in range(a+1,a+L+1)
                 for j in range(i+1,a+L+1))
        sole[a]=max(sole[a+1],basic-priv)
    l=k-2
    q=prices(k)[0]
    active=[s for s in range(l,MAX-1) if 2*shifted(s)<q]
    other=min([U*comb(l,2)]+[off(s,2) for s in active])
    assert 2*other>=U*q
    hub=[0]*l
    mix=[0]*l
    for a in range(l-2,0,-1):
        val=[individual(1,-a,s,2) for s in active]
        m=min([U*comb(l,2)]+[x[0] for x in val])
        p=min([U*comb(l,2)]+[x[1] for x in val])
        mix[a]=max(mix[a+1],2*(U*q-m-other))
        hub[a]=max(hub[a+1],mix[a],U*q-2*p)
    return sole,hub,mix

def local(n,D,d,l,price,guard):
    A=m(n)-D
    o=n-width(A)
    B=bnd(n,d)
    cap=2*(B-l-1)
    if cap<=0:return 0
    if not A:return cap*price[1]
    exterior=(o//d+2 if o else 0)*(1 if guard else 2)
    total=last=0
    for a in range(1,min(l-1,B-l)):
        if not price[a]:break
        inside=4*(a+2) if not guard or A<=n*(a+2)*d else 0
        now=min(cap,exterior+inside)
        total+=(now-last)*price[a]
        last=now
        if now==cap:break
    return total

def charges12(n,k,D):
    sole,hub,mix=charges(k)
    l=k-2
    total=0
    for d in range(1,(n-1)//(l-1)+1):
        B=bnd(n,d)
        v=(B-3)//(l-3)
        cost=local(n,D,d,l,hub,False)
        if d>=2:
            leaf=local(n,D,d,l,mix,False)
            cost+=max(leaf,(d-1)*v*mix[1])
            if d>=3:cost=max(cost,3*leaf)
        total+=cost+2*U*local(n,D,d,l+1,sole,True)
    return (total+2*U-1)//(2*U)

def extra(n,k,D,q):
    L=k-1
    basic=comb(L,2)-L//2
    assert q>=basic
    return (q-basic)*one_label(n,k,D)+charges12(n,k,D)

def missing(w,z):
    a=(isqrt(1+8*z)-1)//2
    return z*(w-2-a)+comb(a+2,3)

@cache
def pool(x):
    return sum(comb(bnd(x,p),3) for p in P)

@cache
def virtual(n):
    return pool(n)-sum(comb(bnd(n,p*q),3) for p,q in combinations(P,2))

@cache
def budget(n,D):
    A=m(n)-D
    gross=comb(n,3)
    cut=virtual(n)
    if A==0:return gross-cut
    return min(gross-cut,
               max(gross-comb(w,3)+missing(w,m(w)-A)-max(0,cut-pool(w))
                   for w in range(width(A),n+1)))

def gapcost(n,h,q):
    # Lower bounds for the two total regular deficits as y increases.
    N=n-1
    z=[0]*n
    t=[0]*n
    cost=[(0,0)]*(h+1)
    base=weighted=0
    for k in range(3,h):
        for d in range(2,N//(k-1)+1):
            b=bnd(n,d)
            w=q-(b-2 if d in P else 0)
            a=min(k,b-k+1)
            base+=a
            weighted+=a*w
            for i in range(1,k):
                v=min(k-i,a)
                z[i*d]+=v
                t[i*d]+=w*v
        cost[k+1]=(base-max(z),weighted-max(t))
    return cost

T=triple(1)

def params(n,h,q):
    N=n-1
    costs=gapcost(n,h,q)
    params=[]
    for y in range(2,h+1):
        delta,rho=costs[y]
        ry=comb(N-1,2)-comb(N-y,2)
        sx=T[max(3,y)][1]
        cap=sum(comb(n-3-j,2)-comb(n-3-j-(h-1),2) for j in range(y-1))
        for x in range(y,h+1):
            rx=comb(N-1,2)-comb(N-x,2)
            sy=T[max(3,x)][1]
            credit=rx*max(0,q-sx)+ry*max(0,q-sy)-rho
            limit=cap+rx+ry-delta
            params.append((credit,limit))
    # Keep the Pareto frontier of the two possible upper bounds.
    ans=[]
    top=-10**12
    for credit,limit in sorted(params,reverse=True):
        if limit>top:
            ans.append((credit,limit))
            top=limit
    return ans

def works(n,h,k,verbose=False):
    assert 150<=n<=MAX and 2<=h<k and k>=13
    q=prices(k)[0]
    if q<bnd(n,2)-2:return False
    J=goal(n)-M(n)-(n-2)
    values=params(n,h,q)
    L=k-1
    q0=min(comb(L,2)-L//2,triple(2)[k][2])
    opts=params(n,h,q0) if q0>=bnd(n,2)-2 else []
    D=m(n)
    while D>=0:
        B=budget(n,D)+extra(n,k,D,q)
        new=max(min((B+credit)//q,limit) for credit,limit in values)-J-1
        if opts:
            B0=budget(n,D)+sum(local(n,D,d,L,charges(k)[0],True) for d in range(1,(n-1)//k+1))
            new=min(new,max(min((B0+credit)//q0,limit) for credit,limit in opts)-J-1)
        if new>=D:
            if verbose:print("fail",n,h,k,D,new)
            return False
        D=new
    return True

def one_test(n,h,k):
 N=n-1
 q=prices(k)[0]
 l=k-1
 q0=min(comb(l,2)-l//2,triple(2)[k][2])
 J=goal(n)-M(n)-comb(N,2)+comb(N-h,2)
 D=m(n)
 assert q>=bnd(n,2)-2
 while D>=0:
    p=budget(n,D)
    top=(p+extra(n,k,D,q))//q
    if q0>=bnd(n,2)-2:
       top=min(top,(p+sum(local(n,D,d,l,charges(k)[0],True) for d in range(1,N//k+1)))//q0)
    if top>J+D:return False
    D=top-J-1
 return True

def one_range(n,lo,hi):
 if lo>hi:return []
 if one_test(n,hi,lo):return []
 if lo==hi:return [lo]
 m=(lo+hi)//2
 return one_range(n,lo,m)+one_range(n,m+1,hi)

if __name__=='__main__':
    bands=[(150,157,18),(158,235,17),(236,289,18),(290,324,19),
           (325,400,0),(401,700,0)]
    for lo,hi,b in bands:
        for n in range(lo,hi+1):
            k=b or ceiling_sqrt(n,1)
            h=isqrt(64*n)//10 if n<=400 else k-1
            assert works(n,h,k),(n,h,k)
            if n>=401:
                assert not one_range(n,k,min(34,8*n//100)),n
        print("Verified",lo,hi,"minimum h2",b or "ceil(sqrt(n))",flush=True)
    print("All one-root joins from ceil(sqrt(n)) to min(34,floor(.08n)) passed on 401..700.")

