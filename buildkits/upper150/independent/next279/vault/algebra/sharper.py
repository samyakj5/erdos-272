"""Larger local triple charges at row thresholds 10 and 11."""
from slotted import *
from math import gcd
QSTAR={10:60,11:80}

@cache
def loss(l,y,z):
    W=set(range(1,l+1))
    W.add(y)
    if z:W.add(z)
    def check(a,b,c):
        g=gcd(a-b,b-c)
        return all(j in W for j in range(min(a,b,c),max(a,b,c)+1,g))
    sy=sum(check(y,i,j)for i in range(1,l+1) for j in range(i+1,l+1))
    if not z:return sy
    sz=sum(check(z,i,j)for i in range(1,l+1) for j in range(i+1,l+1))
    both=sum(check(y,z,i)for i in range(1,l+1))
    return sy,sz,both

@cache
def united(k):
    l=k-2;q=QSTAR[k]
    H=[0]*l;B=[0]*l
    for a in range(1,l-1):H[a]=loss(l+1,-a,0)
    assert loss(l+1,1-l,0)==1
    H[1]=max(H[1],10)
    cases=[]
    for L in range(l,S.MAX-1):
        if 2*S.shifted(L)>=q:continue
        for a in range(1,L-1):
            mx=max(0,loss(L,-a,0)+1+q-L*L+(0 if L==l else L//2))
            if mx:
                assert a<=l-2
                B[a]=max(B[a],mx)
                H[a]=max(H[a],mx)
            for b in range(a,2*L+1):
                for z in [-b,L+1+b]:
                    if z==-a:continue
                    t=max(0,q-L*L+sum(loss(L,-a,z)))
                    if t:
                        assert a<=l-2
                        cases.append((a,b,t))
    for a,b,t in sorted(cases,reverse=True):
        if b>l-2:
            H[a]=max(H[a],t)
        else:
            H[a]=max(H[a],(t+1)//2 if a==b else t-H[b])
    for a in range(l-3,0,-1):
        B[a]=max(B[a],B[a+1])
        H[a]=max(H[a],H[a+1])
    assert all(H[a]+(H[b] if b<=l-2 else 0)>=t for a,b,t in cases)
    return H,B

def ordinary(M,D,d,l,price):
    A=S.m(M)-D
    b=S.bnd(M,d)
    cap=2*max(0,b-l)
    if not cap:return 0
    if not A:return cap*price[1]
    O=M-width(A)
    ext=2*(O//d+2) if O else 0
    ret=last=0
    for a in range(1,l-1):
        now=min(cap,ext+4*(a+2))
        ret+=(now-last)*price[a]
        last=now
    return ret

@lru_cache(30000)
def surcharge(M,D,k):
    l=k-2
    H,T=united(k)
    total=0
    for d in range(1,(M-1)//(l-2)+1):
        b=S.bnd(M,d)
        v=(b-3)//(l-3)
        a=ordinary(M,D,d,l,H)
        if d>=2:
            b1=ordinary(M,D,d,l,T)
            a+=max(b1,(d-1)*v*T[1])
            if d>=3:a=max(a,3*b1)
        total+=a+2*max(0,b-2*l)
        if d%2==0:
            B=S.bnd(M,d//2)
            if (l-1)*d<M:
                per=max(4,(l+1)//2)
                spent=per*B
                if d>=4:
                    spent+=max(min(2,d//2-1)*per*B,d*v*(l//2))
                total+=spent+4*B+16
            positions=max(0,B-6)
            blocks=(positions//2+2)//3+((positions+1)//2+2)//3
            total+=blocks*(16 if k==10 else 8)
        if d%3==0 and (l-1)*d<M:
            total+=6*S.bnd(M,d//3)
    return total
def price3(B,G):
    k=B.lower();q=QSTAR[k]
    N=B.N;M=B.M
    region=projected(N,M,G)
    if not region:return -1
    V,D=region
    extra=(q-comb(k-1,2))*ONE(N,M,k,G)+surcharge(M,D,k)
    if B.branch==2:extra+=2*q
    return 4*((V+extra-basecost(N,M,B.K,q))//q+2)+1
def steep(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=(INF,0,'skip')
    if level and B.lower() in QSTAR:
        q=price3(B,G)
        if q<G.D:old=((q+B.budget4())//4+1,0,'higher')
        if early is not None and old[0]<=early:return old
    return min(old,bridge(B,G,limit,level,refined,dbg,early))
verifier.estimate=steep
if __name__=='__main__':
    args=[int(x)for x in sys.argv if x.isdigit()]
    if args:trial(*args)
    else:
        for k in [10,11]:print(k,united(k),surcharge(160,5000,k))
        for line in open('searchdeep160.log'):
            p=line.index(') (')+1;B=eval(line[:p]); delta,case,geo,c,G=eval(line[p+1:])
            if B.lower() not in QSTAR:continue
            v,t,form=steep(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            print(B.N,B.K,B.H,B.branch,c-q,v-q,form,t,ONE(B.N,B.M,B.lower(),G),(price3(B,G)+B.budget4())//4+1-q,flush=True)
