"""Maximum weighted packing of three- and four-term singleton petals."""
from functools import lru_cache

@lru_cache(10000)
def score(l,r,ban,y,hits):
    # Relative to c=0, available interval [-l,r], ban other excluded roots.
    def good(*pts):
        if any(x< -l or x>r or x in ban for x in pts):return False
        if -y in pts or any(h.isdisjoint(pts)for h in hits):return False
        for j in range(2,len(pts)+2):
            if y%j==0 and all(y//j*k in pts for k in range(1,j)):return False
        return True
    def side(d):
        if good(d,2*d):return 2
        return int(good(d,2*d,3*d))
    def rung(d):
        if good(d,-d):return 2
        return int(good(d,-d,2*d) or good(d,-d,-2*d))
    total=0
    for odd in range(1,max(l,r)+1,2):
        d=odd;v=[0,-100,-100,-100]
        while d<=max(l,r):
            h=rung(d)
            a=side(d);b=side(-d)
            v=[max(max(v),v[0]+h),
               max(v[0],v[2])+a if a else -100,
               max(v[0],v[1])+b if b else -100,
               v[0]+a+b if a and b else -100]
            d*=2
        total+=v[0]
    return total

"""Interior and cross pair payment with separate effective intervals at each root."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
"""Private exterior supports, grouped about short petals."""
from functools import lru_cache
from math import comb,gcd
@lru_cache(30000)
def layer(w,c,signed,t,hits):
    m=w-1-c if signed>0 else c
    h=w-1-m
    g=abs(signed);fee=0
    for d in range(1,g):
        if g%d or any(all(x%d for x in h)for h in hits):continue
        r=g//d
        def keys(k):return sum(gcd(u,r)==1 for u in range(1,k+1))
        cost=min([keys((m//(a*d))*a)for a in range(2,r)if r%a==0 and a*d<=m]+[1000])
        if g<=h:cost=min(cost,keys(r))
        pos=max(0,t-cost)
        neg=max(0,t-keys(min(h//d,r))) if d<=h else 0
        fee+=pos+neg
    return fee

from guard89 import save
from guard98 import single
import nearest126
from cloud45 import few
from active99 import none

@lru_cache(6000)
def menu(n,w,p,roots,i,z,lo,hi,ell,obligations):
    c=roots[i]
    o=n+lo-hi;v=hi-lo-1-i
    left=c-lo+1;right=hi-c
    ext=(*range(-ell,lo),*range(hi,n-ell))
    assert len(ext)==o
    def point(x):return 1<<(ell+x)
    mask=((1<<(hi-lo))-1)<<(ell+lo)
    hit=tuple(frozenset(x-c for x in range(p-R+1,p+R)
            if (p-x)%d==t and x not in roots[:i])
            for d,R,t in obligations if (p-c)%d!=t)
    assert all(all(lo<=c+x<hi for x in row)for row in hit)
    Z=2*z+o*v+3*comb(o,2)
    for d in range(-n//4,n//4+1):
        if not d:continue
        if c-2*abs(d)<-ell or c+2*abs(d)>=n-ell:continue
        if any(h.isdisjoint((d,-2*d,2*d))for h in hit):continue
        a,b=sorted((c+d,c-2*d))
        if lo<=a<p<b<hi and (a+1-lo)*(hi-b)<=z:Z+=2
    # The only crooked triple with two exterior points and fewer
    # than two unspanned cross pairs uses 2d,3d on the same side.
    for sign,arm,edge,opposite in ((1,hi-c-1,n-ell-c-1,c-lo),(-1,c-lo,c+ell,hi-c-1)):
        for v0 in range(arm//2+1,edge//3+1):
            for k0 in (2,3):
                if k0*v0>opposite:continue
                X=(sign*v0,sign*2*v0,sign*3*v0,-sign*k0*v0)
                if any(c+v in roots[:i]for v in X)or any(row.isdisjoint(X)for row in hit):continue
                a,b=sorted((c+X[0],c+X[-1]))
                if a<p<b and (a+1-lo)*(hi-b)<=z:Z+=1
    fees=Z-2*z-o*v-3*comb(o,2)
    opt=[]
    for k,y in enumerate(ext):
        Z+=layer(hi-lo,c-lo,y-c,4,hit)
        other=2*c-y
        cap=(score(c-lo,hi-1-c,tuple(x-c for x in roots[:i]),y-c,hit)+1)//2
        opt.append((point(y),(k,),2,min(cap,v//2)))
        if other in ext and y<other:
            avail=min(v,len(frozenset.intersection(*hit)))if hit else v
            opt.append((point(y)|point(other),(k,ext.index(other)),1,avail))
        for b in (other,(c+y)//2 if (c+y)%2==0 else -ell-1):
            if not (lo<=b<hi) or b in roots[:i]:continue
            if b<p:u=min(hi-1-p,z//(b+1-lo))
            elif b>p:u=min(p-lo,z//(hi-b))
            else:continue
            if u and hit:
                values=range(hi-u,hi)if b<p else range(lo,lo+u)
                u=sum(x not in roots[:i] and all(x-c in h or b-c in h for h in hit)for x in values)
            if u:opt.append((point(y)|point(b),(k,),1,u))
    return (Z,o,v,mask,tuple(opt)),fees
import sys
if '--fast104' in sys.argv or '--auditsupport' in sys.argv:
    from support104 import short
else:
    from weight100 import short

@lru_cache(6000)
def across(n,L,A,T,z,r,s,Q,left,right,obligations,skip):
    p=A-1;w=A+T-1;o=n-w
    keys=[(p,0,w,z)]
    for i in range(1,max(r,s)+1):
        if i<=r:
            a=left[i-1]
            keys.append((p-i,0,w-a,z-(A-i)*a-sum(right[:i-1])-sum(left[:i-1])))
        if i<=s:
            b=right[i-1]
            keys.append((p+i,b,w,z-(T-i)*b-sum(left[:i])-sum(right[:i-1])))
    roots=tuple(c for c,l,h,u in keys)
    idx=[];extra=0
    for i,(c,l,h,u) in enumerate(keys):
        if u<0:return (0,0)
        d=min(c-l+1,h-c)
        a=n+l-h
        if a>9 or d<=2*len(roots) or 2*d<=max(c-l,h-c-1)+a :
            R,S,j=(A,T,p-c)if c<=p else(T,A,c-p)
            x=a-o
            W=a*(n-2-i)-comb(a,2)+z-(R-j)*x
            extra+=2*(W+few(n,L,R,S,j,z,x))
        else:idx.append(i)
    X=left[-1]if r else 0;Y=right[-1]if s else 0
    ans=raw=0
    for ell in range(o+1):
        options=tuple(menu(n,w,p,roots,i,keys[i][3],keys[i][1],keys[i][2],ell,obligations)for i in idx)
        cost=splitshort(tuple(r for r,f in options))+extra
        gains=[0]*(r+s+1)
        for i,(_,fees) in zip(idx,options):
            c,l,h,u=keys[i]
            cells=nearest126.cap(n,ell,c,p,roots[:i],u,l,h,Q,obligations)
            gains[c-p+r]=max(0,2*u+fees-4*cells)
        deduct=nearest126.saveat(n,L,A,T,r,s,Q,X,Y,ell,tuple(gains),obligations,skip)
        if not skip and len(idx)==len(roots):deduct=max(deduct,single(n,L,A,T,r,s,Q,left,right,ell))
        ans=max(ans,cost-deduct)
        raw=max(raw,cost-sum(gains))
    return ans,raw

@lru_cache(6000)
def bill(n,L,A,T,z,r,s,Q,p,q,square,obligations,skip=0):
    o=n+1-A-T
    if o>9 or r+s>8 or min(A-r,T-s)**2<=z:return (10**9,10**9)
    U=(A-Q)*(T-Q) if Q else 0
    def limit(a,k):
        if not k:return 0
        return min(z//(a-k),(z-U)//(Q-k)if Q else z)
    xl=limit(A,r);yl=limit(T,s)
    xl=min(xl,T-square);yl=min(yl,A-square)
    if o+max(xl,yl)>9:return (10**9,10**9)
    val=raw=0
    for x in combinations_with_replacement(range(xl+1),r):
        X=x[-1]if r else 0
        for y in combinations_with_replacement(range(yl+1),s):
            Y=y[-1]if s else 0
            u=sum(x)+sum(y)
            if u+X*(A-1-r)+Y*(T-1-s)-X*Y>z:continue
            if Q and u+X*(Q-1-r)+Y*(Q-1-s)+U>z:continue
            budget,full=across(n,L,A,T,z,r,s,Q,x,y,obligations,skip)
            val=max(val,q*budget//2-2*p*u)
            raw=max(raw,q*full//2-2*p*u)
    return val,raw


def splitshort(options):
    if len(options)<=7:return short(options)
    return min(short(options[:7])+short(options[7:]),short(options[:-7])+short(options[-7:]))
