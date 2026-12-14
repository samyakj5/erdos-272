"""Local private triple prices at sizes 10 and 11."""
from field import *
QT={10:63,11:80}
@cache
def tablet(k):
    l=k-2;q=QT[k]
    H=[0]*l;B=[0]*l
    for a in range(1,l-1):H[a]=loss(l+1,-a,0)
    assert loss(l+1,1-l,0)==1
    H[1]=max(H[1],14 if k==10 else 10)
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
    if k==10:assert H[2]>=1
    return H,B

def endcost(b,d,o,price,L):
    width=max(0,b-L-1)
    stages=(width+L-2)//(L-1)
    if not width:return 0
    last=ret=0
    ext=2*(o//d+2) if o else 0
    for a in range(1,len(price)-1):
        now=min(2*width,2*(a+1)*stages,ext+4*(a+2))
        ret+=(now-last)*price[a]
        last=now
    return ret

def mand(M,spacing,o,z,a,l):
    # A label on the specified fine grid, with the first forbidden term <= l away.
    u=a-l
    B=S.bnd(M,spacing)
    if u<=0:return B
    width=max(l,z//u)
    E=2*width
    if u*u>z:E=min(E,max(width+l,2*u-ceilroot(4*(u*u-z))))
    E+=o
    return min(B,E,2+max(0,E-2)//spacing)
def capextra(M,d,o,z,a,f):
    m=(2*f+1)*d//2
    return mand(M,d//2,o,z,a,m)

@lru_cache(50000)
def united_loss(M,k,j,h,o,z,a):
    # Price K=10 on rows of size 10 and/or J=11 on all larger rows.
    t,bp=tablet(k);l=k-2
    if j>k:
        t1,t2=tablet(j)
        H=[max(x,y)for x,y in zip(t,t1)]
        B=[max(x,y)for x,y in zip(bp,t2)]
        # at gap l−1 only the larger price needs the full table
    else:H=t;B=bp
    total=0
    for d in range(1,(M-1)//(l-2)+1):
        b=S.bnd(M,d)
        v=(b-3)//(l-3)
        hub=endcost(b,d,o,H,l-1)
        if d>=2:
            leaf=endcost(b,d,o,B,l)
            hub+=max(leaf,min(h,d-1)*v*B[1])
            if d>=3:hub=max(hub,3*leaf)
        total+=hub+2*max(0,b-2*l)
        if j>k:
            others=1 if t2[l-1]==0 else min(h+1,d)
            total+=2*max(0,b-2*l)*max(t1[l-1],t2[l-1])*others
            total+=2*max(0,b-2*l-2)
        if d%2==0:
            half=capextra(M,d,o,z,a,2)
            if (l-1)*d<M:
                per=max(4,(j-1)//2)
                spent=per*half
                if d>=4:
                    spent+=max(min(2,d//2-1)*per*half,min(2*h,d)*v*((j-2)//2))
                total+=spent+4*half+16
            grid=S.bnd(M,d//2)
            pos=max(0,grid-6)
            blocks=(pos//2+2)//3+((pos+1)//2+2)//3
            n3=capextra(M,d,o,z,a,3)
            total+=min(blocks,(n3+8)//3)*(22 if k==10 else 8)
        if d%3==0 and (l-1)*d<M:
            total+=6*mand(M,d//3,o,z,a,3*d)
    return total
def unipr(B,G,k=None):
    L=B.lower() if k is None else k
    if L==B.lower():Y=B
    else:Y=Joint(B.N,B.M,L,L,L,max(B.V,L),False,1)
    return Geometry(Y,G,2).near(1)
def price63(B,G,j=None,cut=False,dbg=False):
    k=B.lower()
    if j is None:j=k
    assert 10<=k<=j<=11
    if j>k:assert B.H>=j
    N=B.N;M=B.M
    region=projected(N,M,G)
    if not region:return -1
    V,D=region
    X=Geometry(B,G,2)
    p=QT[k];q=QT[j]
    e=p-comb(k-1,2)
    U=unipr(B,G,k)
    extra=e*U
    if j>k:
        extra+=(q-comb(j-1,2)-e)*unipr(B,G,j)
        extra+=(q-p)*(star(M,1,B.V)-(M-2 if B.branch==1 and not cut else 0))
    L=united_loss(M,k,j,B.V,G.hi,G.hz,min(X.A,X.T))
    extra+=L
    if B.branch==2:
        reserve=2
        if isinstance(B,Slender) and not B.pair:
            r=(M-1)//(B.K-1) if B.V>B.K else 0
            if B.H<=B.K:r=max(r,B.K*(B.K-1)+1)
            reserve=min(reserve,r-N+2)
        extra+=reserve*q
    if cut:
        assert B.branch==1
        extra-=q*(N-2-B.K)
    if dbg:print('price63',k,j,V,D,L,U,extra,basecost(N,M,B.K,q))
    return 4*((V+extra-basecost(N,M,B.K,q))//q+2)+1

def sixty(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=(INF,0,'skip')
    if B.lower() in QT and level:
        js=[B.lower()]
        if B.lower()==10 and B.H>=11:js.append(11)
        for j in js:
            q=price63(B,G,j,False,dbg)
            old=min(old,((q+B.budget4())//4+1,j,'sixty'))
        if early is not None and old[0]<=early:return old
        if B.branch==1:
            X=Geometry(B,G,2);w=0;poor=INF
            for t in range(1,(B.K-2)//3+2):
                if t>1:w+=X.near(t-1)
                poor=min(poor,(adjcost(B,t)+w)//t)
            for j in js:
                q=price63(B,G,j,True)
                old=min(old,(max(poor,(q+B.budget4())//4+1),j,'high63'))
        if early is not None and old[0]<=early:return old
    return min(old,field(B,G,limit,level,refined,dbg,early))
verifier.estimate=sixty
if __name__=='__main__':
    args=[int(x) for x in sys.argv if x.isdigit()]
    if args:survey(*args)
    else:
        for line in open('../../independent/next279/checks/hunt2.log'):
            p=line.index(') (')+1;B=eval(line[:p]);delta,case,geo,c,G=eval(line[p+1:])
            if B.N>170 or B.lower() not in QT:continue
            val=sixty(B,G)
            q=(B.budget4()+G.minimum(B.N))//4
            print(B.N,B.K,B.H,B.branch,delta,(price63(B,G,dbg=True)+B.budget4())//4+1-q,val[0]-q,val[2],flush=True)
