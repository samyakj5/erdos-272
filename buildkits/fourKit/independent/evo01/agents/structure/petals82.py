"""Private exterior supports, grouped about short petals."""
from functools import lru_cache
from math import comb,gcd
@lru_cache(30000)
def layer(w,c,signed,t):
    m=w-1-c if signed>0 else c
    h=w-1-m
    g=abs(signed);fee=0
    for d in range(1,g):
        if g%d:continue
        r=g//d
        def keys(k):return sum(gcd(u,r)==1 for u in range(1,k+1))
        cost=min([keys((m//(a*d))*a)for a in range(2,r)if r%a==0 and a*d<=m]+[1000])
        if g<=h:cost=min(cost,keys(r))
        pos=max(0,t-cost)
        neg=max(0,t-keys(min(h//d,r))) if d<=h else 0
        fee+=pos+neg
    return fee
@lru_cache(30000)
def bills(n,A,T,r,s,t):
    w=A+T-1;o=n-w
    return max(sum(layer(w,c,y-c,t)for y in (*range(-i,0),*range(w,n-i))for c in range(A-r-1,A+s))for i in range(o+1))
def probe(n,A,T,z,r,s):
 o=n+1-A-T
 M=1+r+s
 v=n-o-1
 peer=M*(z+comb(o,2))
 free=o*(M*v-comb(M,2))
 for t in range(4,11):
    card=M*o+o*o//4
    # Each short support that is not rich pays for at most t rows.
    sparse=t*card
    double=(o*v)//2+v
    high=M*v
    one=v+t*(o+o//2-1)+(M-1)*v
    single=v+t*(o+o//2-1)+(M-1)*4*t
    two=M*v+4*t
    many=max(sparse,double,high,one,single,two)
    fee=bills(n,A,T,r,s,t)
    amount=peer+(free+(t-2)*many+fee)//t
    print(n,A,T,r,s,t,sparse,double,high,one,single,two,peer,free,fee,amount)
if __name__=='__main__':
 for m in (1,2):probe(61,27,28,4,0,m)

@lru_cache(30000)
def root_limit(n,A,T,z,r,s,known=False):
    d=min(A-r,T-s)
    o=n+1-A-T
    M=1+r+s
    v=n-o-1
    if (d<=z and not known) or 2*d<=max(A-1+s,T-1+r)+o or o<2:return 10**6
    free=o*(M*v-comb(M,2))
    peer=M*comb(o,2)
    best=10**6
    for t in (4,5,6,7):
        sparse=t*(M*o+o*o//4)
        slots=v
        v-=M-1
        # Every small ordinary trace uses at most t interior positions.
        # Rich classes have more than t such petals.
        double=max(o*v//2,v+min(o*v//2,2*v+(o-2+(o-2)//2)*t))
        q=min(M,o//2)
        common=q*v+(M-q)*(v//2)
        reduced=min(common,2*v+max(0,M-2)*(t-1))
        one=max(common,reduced+t*(o+o//2-1))
        single=v+t*(o+o//2-1)+(M-1)*4*t
        two=max(common,reduced+4*t)
        v=slots
        many=min(free//2,max(sparse,double,one,single,two)+o*comb(M,2))
        fee=bills(n,A,T,r,s,t)
        amount=M*z+(free+(t-1)*peer+(t-2)*many+fee)//t
        best=min(best,amount)
    return best

@lru_cache(80000)
def rooted(n,A,T,z,r,s,Q):
    # Remove the two terminal strips uncovered from at least one selected root.
    U=(A-Q)*(T-Q) if Q else 0
    def bound(a,r):
        w=z//(a-r) if r else 0
        if Q:w=min(w,(z-U)//(Q-r))
        return w
    x0=bound(A,r);y0=bound(T,s)
    if x0>6 or y0>6:return 10**6
    val=0
    for x in range(x0+1):
        for y in range(y0+1):
            remain=z-x*(A-r)-y*(T-s)+x*y
            if remain<0:continue
            val=max(val,root_limit(n,A-y,T-x,remain,r,s,True))
    return val
