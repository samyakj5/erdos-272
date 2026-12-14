"""Simultaneous constraints on the closest partner and regular intervals."""
from silt61 import *
import silt61,nearest61
from functools import lru_cache

@lru_cache(12000)
def through_masks(n,h,L,p,c):
    rows=[(),()]
    for d in range(2,(n-1)//(L-1)+1):
        lengths=[]
        for s in range(L,h):
            starts=[]
            for j in range(s):
                x=c-j*d
                if x<0 or x+d*(s-1)>=n or x+d*(s-1)<p: continue
                mask=sum(1<<(y-p+n) for y in range(x,x+d*s,d))
                starts.append((j,mask))
            lengths.append(tuple(starts))
        v=large_grid(n,h,d,p)
        rows.append((capacity(n,L,d),max(v),v[c%d],tuple(lengths)))
    return tuple(rows)

@lru_cache(180000)
def expenses(n,h,L,p,r,restricted,permit):
    result=[0,0]
    for cap,U,V,lengths in through_masks(n,h,L,p,p-r)[2:]:
        for i,starts in enumerate(lengths):
            a=[j for j,mask in starts if mask&permit]
            w=len(a)
            if i==0 and restricted and w>2:w=2+int(a[-1]-a[0]==L-1)
            V+=w
        result.append(cap-max(U,V))
    return tuple(result)

@lru_cache(80000)
def options(n,h,L,r,o,z,e,x,y,restricted,goal):
    # Assume the number of measured members containing c exceeds goal.
    # A partner u of minimum visible cost must have price above low.
    # Each other partner v satisfies price(v)>=price(u) and
    # price(v)+price(u)>two.
    f=rates(n,L,1)
    low=goal-f[h-1]+h-1
    two=goal-f[h-2]+2*(h-2)
    if r>=x:return ((1<<(2*n+1))-1,)
    a=[max(0,y-z//(x-i)) for i in range(x)]
    b=[min(a[i],max(0,(h if i<r else L if restricted else 3)-1-i))for i in range(x)]
    point=[]
    for w in range(1-n,n):
        if w==-r: continue
        if w<=-x or w>=y:t=INF
        elif w<=0 or r==0:
            depth=(x-max(r,-w))if w<=0 else y-w
            t=mosaic.exact(o+z//depth,abs(r+w))
        else:t=visible(n,o,z,x-r,y-w,r+w)
        if t>low:point.append((t,w))
    if len(point)<h:return ()
    point.sort(reverse=True)
    out=[]
    for cost in sorted(set(t for t,w in point)):
        threshold=max(cost,two-cost+1)
        chunk=0
        for t,w in point:
            if t<threshold:break
            chunk|=1<<(n+w)
        if not chunk:continue
        if threshold==cost: masks=[chunk]
        else:masks=[chunk|(1<<(n+w)) for t,w in point if t==cost]
        for permit in masks:
            if permit.bit_count()<h:continue
            if any(permit&old==permit for old in out):continue
            if not (permit>>n)&1:
                ell=n-(permit&((1<<n)-1)).bit_length()+1
                right=permit>>(n+1)
                if not right or ell>n:continue
                rho=(right&-right).bit_length()
                if sum(max(b[i],min(a[i],rho)if i<ell else 0)for i in range(x))>e:continue
            out=[old for old in out if old&permit!=old]
            out.append(permit)
    return tuple(out)

def rescue(n,h,L,x,y,r,held,restricted,o,z,e,off,top,goal,loss,dbg,budget2=INF,rw=INF):
    # top is an upper on root plus the adjusted off-root count.
    if r>=x:return False
    while goal+loss<top:
        opts=options(n,h,L,r,o,z,e,x,y,restricted,goal+loss-off)
        if not opts:return True
        least=INF
        for p in range(max(x-1,r),n-y+1):
            if goal+sum(map(max,held,nearest61.fixed(n,h,L,p,p-r,restricted)))>=min(least+goal,top):continue
            for perm in opts:
                charge=expenses(n,h,L,p,r,restricted,perm)
                current=sum(map(max,held,charge))
                if current<=loss:
                    if dbg:print('tide miss',p,r,x,y,'goal',goal,'off',off,'top',top,'loss',loss,'held',held,'price',charge,'permit',[w for w in range(-p,n-p)if (perm>>(n+w))&1])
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
