"""Exact per-set and aggregate verification for strong.md."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from functools import cache
from collections import Counter
from math import gcd,comb
from itertools import combinations
from tworoot import (eligible,local,charges,bnd,budget,goal,M,m,MAX,P)
from fringe import U,individual,positions,shifted,rates,phi,A,stronger
if not __debug__:
    raise RuntimeError('Run with assertions enabled')
Q={13:100,14:120,15:150,16:170,17:196}

@cache
def labels(L,f):
 tags=[]
 for v in [1,2]:
    lo=1-f*(L-1) if v==1 else max(v-(L-1)**2,2-f*(L-1))
    for y in range(lo,((L+1)*v)//2+1):
        if v==1 and y>=0:continue
        if gcd(v,y)!=1:continue
        val=individual(v,y,L,f)[-1]
        tags.append((val,y*(2//v)))
        if 2*y!=(L+1)*v:tags.append((val,(L+1)*2-y*(2//v)))
 return sorted(tags)

def run(L,f,target):
 other=min(individual(v,y,L,f)[-1] for v in range(3,f+2) for y in range(v-(L-1)**2,((L+1)*v)//2+1) if gcd(v,y)==1)
 B=U*comb(L,2)
 tested=0
 P=list(range(2,2*L+1,2))
 def bit(y):
    assert y+300>0
    return 1<<(y+300)
 def needs(r,y,z,t):
    H=positions(2,y,z,t,L,r)
    return 1 if H is None else sum(bit(h) for h in H)
 @cache
 def fees(r,y):
    return list(Counter(needs(r,y,i,j) for i,j in combinations(P,2)).items())
 @cache
 def double(r,y,z):
    return list(Counter(needs(r,y,z,i) for i in P).items())
 def exact(Y,r):
    X=sum(bit(y) for y in Y)
    a=sum(c for y in Y for h,c in fees(r,y) if h&X!=h)
    b=sum(c for y,z in combinations(Y,2) for h,c in double(r,y,z) if h==1 or (len(Y)==r and h&X!=h))
    return (a+b)*U
 best=target*U
 eg=None
 for r in range(f+1):
    tags=labels(L,r) if r else []
    for m in range(r+1):
        base=(f-r)*other+(r-m)*B
        def find(Y,idx,cost):
            nonlocal tested,best,eg
            rem=m-len(Y)
            if idx+rem>len(tags):return
            if cost+sum(tags[i][0] for i in range(idx,idx+rem))>=best:return
            if not rem:
                tested+=1
                z=base+exact(Y,r)
                if z<best:best=z;eg=(r,Y)
                return
            for j in range(idx,len(tags)-rem+1):
                v,y=tags[j]
                if cost+rem*v>=best:break
                find(Y+[y],j+1,cost+v)
        find([],0,base)
 assert best>(target-1)*U,(L,f,tested,best,eg)
 print('Half-grid cases',L,f,tested,'lower bound',(best+U-1)//U,flush=True)

def verify_prices():
    for k,q in Q.items():
        assert rates()[k+1]>=q
        l=k-2
        assert 2*comb(l,2)-2*(l//2)-4+l-3>=q
        assert 2*comb(l,2)-2>=q
        z=0
        for L in range(k-1,1,-1):
            f=k-L
            z+=phi[L]*A(k,L)
            if f<3 or max(z,f*shifted(L))>=q:continue
            assert 2<=f<=8
            if stronger(L,f)<q:run(L,f,q)


@cache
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
        e2=eligible(n,D,d*(2*L-6)+2) if a==2 else 0
        stars=excess
        if d>=2:
            stars+=max(2*a,a*(d-1))
            stars=max(stars,3*a)+d*(v-a)
        total+=e+e2+stars
    return total

@cache
def strongcharges(k):
    sole=charges(k)[0]
    l=k-2
    q=Q[k]
    active=[s for s in range(l,MAX-1) if 2*shifted(s)<q]
    other=U*comb(l,2)-U//2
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

def charges12(n,k,D):
    sole,hub,mix=strongcharges(k)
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


@cache
def gridfee(B,q,k,u):
    def cost(w):
        x=q*(m(B)-m(w))-comb(B,3)+comb(w,3)-comb(max(0,w-q),3)
        for i in range(3,min(k,w+1)):
            a=min(i,w-i+1)
            x+=(q-i+2)*(a-max(0,min(a,i-u)))
        return x
    return min(cost(w) for w in range(B+1))
@cache
def loss(n,q,k):
    gain=[0]*n
    total=0
    for d in range(2,(n-1)//2+1):
        B=bnd(n,d)
        def acc(u):
            if d in P:return gridfee(B,q,k,u)
            return q*sum(min(i,B-i+1)-max(0,min(i-u,B-i+1)) for i in range(3,min(k,B+1)))
        t=acc(k)
        total+=t
        for u in range(1,min(B,k-1)):
            gain[u*d]+=t-acc(u)
    return total-max(gain)

def second(n,k,q,verbose=False):
    assert q==Q[k] and k<=n<=MAX
    J=goal(n)-M(n)-(n-2)
    rho=loss(n,q,k)
    D=m(n)
    while D>=0:
        B=budget(n,D)+extra(n,k,D,q)-rho
        new=B//q-J-1
        if new>=D:
            if verbose:print('failed',n,k,D,new)
            return False
        D=new
    return True

if __name__=='__main__':
    verify_prices()
    for lo,hi,k in [(150,230,14),(231,300,15),(301,350,16),(351,400,17)]:
        for n in range(lo,hi+1):
            assert second(n,k,Q[k]),(n,k)
        print('Second threshold',lo,hi,k,Q[k],'passed',flush=True)

