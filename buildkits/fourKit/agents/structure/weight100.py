"""Interior and cross pair payment with separate effective intervals at each root."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from petals82 import layer
from guard89 import save
from guard98 import single
from guard100 import saveat
from cloud45 import few
from active99 import none

@lru_cache(80000)
def menu(n,w,p,roots,i,z,lo,hi,ell):
    c=roots[i]
    o=n+lo-hi;v=hi-lo-1-i
    left=c-lo+1;right=hi-c
    ext=(*range(-ell,lo),*range(hi,n-ell))
    assert len(ext)==o
    def point(x):return 1<<(ell+x)
    mask=((1<<(hi-lo))-1)<<(ell+lo)
    Z=2*z+o*v+3*comb(o,2)
    for d in range(-n//4,n//4+1):
        if not d:continue
        if c-2*abs(d)<-ell or c+2*abs(d)>=n-ell:continue
        a,b=sorted((c+d,c-2*d))
        if lo<=a<p<b<hi and (a+1-lo)*(hi-b)<=z:Z+=2
    opt=[]
    for k,y in enumerate(ext):
        Z+=layer(hi-lo,c-lo,y-c,4)
        other=2*c-y
        opt.append((point(y),(k,),2,v//2))
        if other in ext and y<other:opt.append((point(y)|point(other),(k,ext.index(other)),1,v))
        for b in (other,(c+y)//2 if (c+y)%2==0 else -ell-1):
            if not (lo<=b<hi) or b in roots[:i]:continue
            if b<p:u=min(hi-1-p,z//(b+1-lo))
            elif b>p:u=min(p-lo,z//(hi-b))
            else:continue
            if u:opt.append((point(y)|point(b),(k,),1,u))
    return Z,o,v,mask,tuple(opt)
@lru_cache(50000)
def short(options):
    m=len(options)
    def search(keys):
        i=len(keys)
        if i<m:
            val=search((*keys,0))
            for mask,K,c,amt in options[i][4]:
                if amt>=5 and all(not q or q&mask for q in keys):
                    val=max(val,search((*keys,mask)))
            return val
        ret=0
        for i,(Z,o,v,inside,opt) in enumerate(options):
            cnt=[0]*o
            for mask,K,c,amt in opt:
                if not keys[i]:amt=min(amt,4)
                price=c*amt
                for j,q in enumerate(keys):
                    if j!=i and q and not mask&q:
                        hits=int(i<j)+(q&inside).bit_count()
                        # If all five positions of a later row are in the other
                        # interval, a size-five singleton may meet five petals.
                        added=3 if i>j and c==2 and mask&options[j][3] else 0
                        price=min(price,c*hits+added)
                        if not price:break
                for x in K:cnt[x]+=price
            ret+=Z+sum(min(v,x)for x in cnt)
        return ret
    return search(())

@lru_cache(50000)
def across(n,L,A,T,z,r,s,Q,left,right):
    p=A-1;w=A+T-1;o=n-w
    keys=[(p,0,w,z)]
    for i in range(1,max(r,s)+1):
        if i<=r:
            a=left[i-1]
            keys.append((p-i,0,w-a,z-(A-i)*a-sum(right[:i-1])))
        if i<=s:
            b=right[i-1]
            keys.append((p+i,b,w,z-(T-i)*b-sum(left[:i])))
    roots=tuple(c for c,l,h,u in keys)
    idx=[];extra=0
    for i,(c,l,h,u) in enumerate(keys):
        if u<0:return (0,0)
        d=min(c-l+1,h-c)
        a=n+l-h
        if a>9 or d<=2*len(roots) or 2*d<=max(c-l,h-c-1)+a or 2*a>=d:
            R,S,j=(A,T,p-c)if c<=p else(T,A,c-p)
            x=a-o
            W=a*(n-2-i)-comb(a,2)+z-(R-j)*x
            extra+=2*(W+few(n,L,R,S,j,z,x))
        else:idx.append(i)
    X=left[-1]if r else 0;Y=right[-1]if s else 0
    ans=raw=0
    for ell in range(o+1):
        options=tuple(menu(n,w,p,roots,i,keys[i][3],keys[i][1],keys[i][2],ell)for i in idx)
        cost=short(options)+extra
        deduct=saveat(n,L,A,T,r,s,Q,X,Y,ell)
        if len(idx)==len(roots):deduct=max(deduct,single(n,L,A,T,r,s,Q,left,right,ell))
        ans=max(ans,cost-deduct)
        raw=max(raw,cost)
    return ans,raw

@lru_cache(80000)
def bill(n,L,A,T,z,r,s,Q,p,q):
    o=n+1-A-T
    if o>7 or r+s>5 or min(A-r,T-s)**2<=z:return (10**9,10**9)
    U=(A-Q)*(T-Q) if Q else 0
    def limit(a,k):
        if not k:return 0
        return min(z//(a-k),(z-U)//(Q-k)if Q else z)
    xl=limit(A,r);yl=limit(T,s)
    if Q:xl=min(xl,T-Q);yl=min(yl,A-Q)
    if o+max(xl,yl)>9:return (10**9,10**9)
    val=raw=0
    for x in combinations_with_replacement(range(xl+1),r):
        X=x[-1]if r else 0
        for y in combinations_with_replacement(range(yl+1),s):
            Y=y[-1]if s else 0
            u=sum(x)+sum(y)
            if u+X*(A-1-r)+Y*(T-1-s)-X*Y>z:continue
            if Q and u+X*(Q-1-r)+Y*(Q-1-s)+U>z:continue
            budget,full=across(n,L,A,T,z,r,s,Q,x,y)
            val=max(val,q*budget//2-2*p*u)
            raw=max(raw,q*full//2-2*p*u)
    return val,raw
