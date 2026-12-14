"""Short range complement. Depends only on standard Python."""
from math import comb,isqrt,gcd
from functools import cache

def width(n,d):return 1+(n-1)//d

def reg(n):
    return sum(max(1,(width(n,d)+1)**2//4-6)for d in range(1,(n-1)//3+1))

def onelabel(n,h,D):
    R=0;L=h-1
    assert L>=5
    for d in range(1,(n-1)//(L-1)+1):
        b=width(n,d)
        v=b//(L-1)
        a=min(2,v);j=(b-1)//(L-1)
        extra=0 if j<3 else 10+max(j-2,8 if j>=4 else 0)
        e=n
        e2=n if a==2 else 0
        A=(n+1)**2//4-3-D
        if 4*d<=n+1 and A>2*d*(n+1-2*d):
            w=n+2-2*d-isqrt(4*(A-d*(n+1)+d*d)-1)-1
            e=min(e,w)
            e2=min(e2,w)
        if d>1:extra=max(3*v,extra+v-a+max(a+v,(d-1)*v))
        R+=extra+e+e2
    return R

def primes(x):
    return tuple(i for i in range(2,x+1)if x%i==0 and all(i%j for j in range(2,isqrt(i)+1)))
@cache
def ideals(g):
    divisors=[i for i in range(2,g+1)if g%i==0]
    out=[]
    def visit(i,D,weight):
        if i==len(divisors):
            grp=[]
            for h in D:
                m=g//h
                p=sum(h*r in D for r in primes(m))
                if p:grp.append((h,p))
            out.append((grp,weight));return
        u=divisors[i]
        if all(u//p in D for p in primes(u)):
            visit(i+1,D+[u],weight-sum(gcd(i,u)==1 for i in range(1,u)))
            visit(i+1,D,weight+2*int(len(primes(u))>=2))
        else:visit(i+1,D,weight)
    visit(0,[1],0)
    return out
@cache
def penalty(n):
    P=[]
    for g in range(2,n):
        def bill(grp,value):
            for h,p in grp:
                r=min(4,(n-1-g)//(g//h))
                counts=[0,1,1+int(h%2==1)]
                value+=p*r-min(counts[i]+counts[r-i]for i in range(max(0,r-2),min(2,r)+1))
            return value
        P.extend([max(bill(group,v) for group,v in ideals(g))]*2)
    return sum(sorted(P,reverse=True)[:3])

def full(n,K):
    if n<K:return 0
    return (n+1)**2//4-comb(K,2) if 2*K<=n+2 else comb(n-K+2,2)
def loss(n,h,c):
    R=0; charges={}
    for d in range(2,(n-1)//3+1):
        a=c//d;t=(n-1-c)//d;b=width(n,d)
        W=[]
        for m in range(4,min(a+t+1,h-1)+1):
            for l in range(max(0,m-1-t),min(a,m-1)+1):
                W.append(tuple(c+j*d for j in range(-l,m-l) if j))
        active=max(0,len(W)+full(a+t+1,h)-full(b,h))
        R+=full(b,4)-full(b,h)-active
        charges[d]=W[:active]
    def gain(V):
        z=[V]*n;U=0
        for d in reversed(charges):
            for P in charges[d]:
                if all(z[x] for x in P):
                    for x in P:z[x]-=1
                    U+=1
        return U-h*V
    return R+max(0,gain(20))
def test(n,h,extra=0):
    r=h*(n-2)-comb(h,2)
    u=9*(n-5)
    B=comb(n,2)+(n+3)//4
    m=reg(n)
    q=B-m-4+extra
    if h==4:return 13*n-59+m-B-1
    for _ in range(20):
        D=r+u-q-1
        if D<0:return D
        if h<6:return D
        W=onelabel(n,h,D+3)
        v=(9*(n-5)+3*penalty(299)+W)//2
        if v>=u:return D
        u=v
    return r+u-q-1
def case(n,h):
    if test(n,h)<0:return 'basic',-1,-1
    for c in reversed(range((n+1)//2)):
        r=loss(n,h,c)
        d=test(n,h,r)
        if d>=0:return 'open',d,c
    return 'hit',-1,-1

if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    print('Fee',penalty(299))
    for a,b,H in ((182,209,11),(210,257,12),(258,299,15)):
        for n in range(a,b+1):
            hit=[]
            for h in range(4,H+1):
                s,d,c=case(n,h)
                assert s!='open',(n,h,d,c)
                if s=='hit':hit.append(h)
            print('PASS',n,H,*hit,flush=True)
