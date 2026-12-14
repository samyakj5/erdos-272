"""The actual k-progressions at steps d and 2d all contain c."""
from tide61 import *
import tide61
from itertools import combinations
@lru_cache(10000)
def starts(L,pos):
    sets=[]
    for j in pos:
        ban=sum(1<<i for i in range(L)if 3<=len(set(range(-j,L-j)) & set(range(-2*i,2*(L-i),2)))<L-1)
        sets.append((j,ban))
    out=[]
    for i in range(min(3,len(pos))+1):
        for chosen in combinations(sets,i):
            if any(y-x not in (1,L-2,L-1)for (x,_),(y,_)in combinations(chosen,2)):continue
            b=0
            for _,v in chosen:b|=v
            out.append((sum(1<<x for x,v in chosen),b,i))
    return tuple(out)
@lru_cache(100000)
def chain_data(n,h,L,p,r,perm):
    assert L in (5,6) and h>L
    ans=[(),()]
    for cap,U,V,lengths in through_masks(n,h,L,p,p-r)[2:]:
        for a in lengths[1:]:
            V+=sum(bool(mask&perm) for j,mask in a)
        a=tuple(j for j,mask in lengths[0] if mask&perm)
        ans.append(tuple((mask,ban,cap-max(U,V+s))for mask,ban,s in starts(L,a)))
    return tuple(ans)
@lru_cache(120000)
def chains(n,h,L,p,r,perm,held):
    A=chain_data(n,h,L,p,r,perm)
    assert len(A)==len(held)
    dct={}
    ans=0
    for d in range(len(A)-1,1,-1):
        val=tuple((mask,max(held[d],cost)+(min(v for u,v in dct[2*d]if not(u&ban)) if 2*d<len(A)else 0))
                  for mask,ban,cost in A[d])
        if d%2==1 or d==2:ans+=min(v for mask,v in val)
        else:dct[d]=val
    return ans
@lru_cache(512)
def width(u):
    W=[0]*15
    for z in range(1,u+1):
        if u%z:continue
        i=2;j=0
        while z>1:
            while z%i==0:
                z//=i;j+=1
            i+=1
        W[j]+=1
    return max(W)
@lru_cache(200000)
def prefix(n,c,g):
    out=[0]
    for i in range(n):
        out.append(out[-1]+width(gcd(g,abs(i-c))))
    return tuple(out)
@lru_cache(100000)
def refine(n,h,L,p,r,x,y,z,e,restricted,bound,perm):
    f=rates(n,L,1)
    low=bound-f[h-1]+h-1
    two=bound-f[h-2]+2*(h-2)
    c=p-r
    good=[]
    for w in range(-p,n-p):
        if not(perm>>(n+w))&1:continue
        assert w!=-r
        a=x-max(r,-w);b=y-max(0,w)
        t=INF
        if min(a,b)>0:
            left=p-x+1
            right=p+y
            if w<=0:
                right-=min(y-1,z//a)
            elif r==0:
                left+=min(x-1,z//b)
            elif a*b>z:
                left+=z//b
                right-=z//a
            else:
                good.append((t,w))
                continue
            F=prefix(n,c,abs(r+w))
            t=F[left]+F[n]-F[right]
        if t>low:good.append((t,w))
    # Only require one minimum-cost partner, then relax to the union
    # of all possibilities at each side.
    if len(good)<h:return 0
    a=[max(0,y-z//(x-i)) for i in range(x)]
    b=[min(a[i],max(0,(h if i<r else L if restricted else 3)-1-i))for i in range(x)]
    union=0
    for price in set(t for t,w in good):
        base=0
        for t,w in good:
            if t>=price and t+price>two:base|=1<<(n+w)
        if base.bit_count()<h-1:continue
        masks=[base] if 2*price>two else [base|(1<<(n+w))for t,w in good if t==price]
        for s in masks:
            if s.bit_count()<h:continue
            if not(s>>n)&1:
                ell=n-(s&((1<<n)-1)).bit_length()+1
                right=s>>(n+1)
                if not right or ell>n:continue
                rho=(right&-right).bit_length()
                if sum(max(b[i],min(a[i],rho)if i<ell else 0)for i in range(x))>e:continue
            union|=s
    return union

def rescue(n,h,L,x,y,r,held,restricted,o,z,e,off,top,goal,loss,dbg,budget2=INF,rw=INF):
    if r>=x:return False
    while goal+loss<top:
        target=goal+loss
        needed1=target-off
        needed2=max(2*target+1-budget2,2*needed1+1-rw)
        F1=rates(n,L,1);F2=rates(n,L,2)
        price=max(needed1,needed2+min(F1[i]-F2[i] for i in (h-2,h-1)))
        opts=options(n,h,L,r,o,z,e,x,y,restricted,price)
        if not opts:return True
        least=INF
        for p in range(max(x-1,r),n-y+1):
            if goal+sum(map(max,held,nearest61.fixed(n,h,L,p,p-r,restricted)))>=min(least+goal,top):continue
            for perm in opts:
                charge=expenses(n,h,L,p,r,restricted,perm)
                current=sum(map(max,held,charge))
                if current<=loss and restricted:current=chains(n,h,L,p,r,perm,held)
                if current<=loss:
                    perm=refine(n,h,L,p,r,x,y,z,e,restricted,price,perm)
                    if not perm: continue
                    current=chains(n,h,L,p,r,perm,held)if restricted else sum(map(max,held,expenses(n,h,L,p,r,restricted,perm)))
                if current<=loss:
                    if dbg:print('bay miss',p,r,x,y,'goal',goal,'price1',price,'off',off,'top',top,'loss',loss,'held',held,'price',charge,'permit',[w for w in range(-p,n-p)if (perm>>(n+w))&1])
                    return False
                least=min(least,current)
        loss=least
    return True

def gates(B,G,limit=8,level=2,refined=True,dbg=False,early=None):
    old=nearest61.rescue
    try:
        nearest61.rescue=rescue
        return silt61.gates(B,G,limit,level,refined,dbg,early)
    finally:
        nearest61.rescue=old
