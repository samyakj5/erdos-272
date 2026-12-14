"""Split-dependent discount with actual exterior distances."""
from functools import lru_cache
from itertools import combinations_with_replacement
from math import comb
from weight129 import menu, short, nearest126, few
from tilt128 import fees

@lru_cache(30000)
def exact(n,L,A,T,ell):
    p=ell+A-1
    if A>T+1 and p*2>n-1 or T>A+1 and p*2<n-1:return fees(n,L,p+1,n-p)
    return (0,)*n

@lru_cache(20000)
def across(n,L,A,T,z,r,s,Q,left,right):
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
    X=left[-1]if r else 0;Y=right[-1]if s else 0
    ans=0
    if any(u<0 for c,l,h,u in keys):return 0
    for ell in range(o+1):
        idx=[];extra=0
        for i,(c,l,h,u) in enumerate(keys):
            d=min(c-l+1 if l+ell else n,h-c if h+ell<n else n)
            a=n+l-h
            if a>9 or d<=2*len(roots) or 2*d<=max(c+ell,n-1-c-ell):
                R,S,j=(A,T,p-c)if c<=p else(T,A,c-p)
                x=a-o
                W=a*(n-2-i)-comb(a,2)+z-(R-j)*x
                extra+=2*(W+few(n,L,R,S,j,z,x))
            else:idx.append(i)
        options=tuple(menu(n,w,p,roots,i,keys[i][3],keys[i][1],keys[i][2],ell,())for i in idx)
        cost=short(tuple(row for row,f in options))+extra
        gains=[0]*(r+s+1)
        for i,(_,fee) in zip(idx,options):
            c,l,h,u=keys[i]
            cells=nearest126.cap(n,ell,c,p,roots[:i],u,l,h,Q,())
            gains[c-p+r]=max(0,2*u+fee-4*cells)
        f=exact(n,L,A,T,ell)
        deduct=0
        for skip in (0,2,3):
            now=nearest126.saveat(n,L,A,T,r,s,Q,X,Y,ell,tuple(gains),(),skip)
            deduct=max(deduct,now+4*f[skip])
        deduct=max(deduct,sum(gains)+4*(f[2]+f[3]))+4*sum(f[4:])
        ans=max(ans,cost-deduct)
    return ans

@lru_cache(30000)
def bill(n,L,A,T,z,r,s,Q,p,q,square):
    o=n+1-A-T
    if o>9 or r+s>6 or min(A-r,T-s)**2<=z:return 10**9
    U=(A-Q)*(T-Q) if Q else 0
    def limit(a,k):
        if not k:return 0
        return min(z//(a-k),(z-U)//(Q-k)if Q else z)
    xl=limit(A,r);yl=limit(T,s)
    xl=min(xl,T-square);yl=min(yl,A-square)
    if o+max(xl,yl)>9:return 10**9
    val=0
    for x in combinations_with_replacement(range(xl+1),r):
        X=x[-1]if r else 0
        for y in combinations_with_replacement(range(yl+1),s):
            Y=y[-1]if s else 0
            u=sum(x)+sum(y)
            if u+X*(A-1-r)+Y*(T-1-s)-X*Y>z:continue
            if Q and u+X*(Q-1-r)+Y*(Q-1-s)+U>z:continue
            budget=across(n,L,A,T,z,r,s,Q,x,y)
            val=max(val,q*budget//2-2*p*u)
    return val
