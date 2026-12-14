from functools import cache
from cloud45 import *
import dart3
@cache
def cap(v,L):
 return sum(min(j,v-j+1)for j in range(L,v+1))
@cache
def pen(v,L):
 return [cap(v,L)-sum(max(0,min(t,v+1-j)-max(t+1-j,1)+1)for j in range(L,v+1))for t in range(1,v+1)]
@lru_cache(120000)
def pay(v,L,l,r,ql,qr):
    # v grid points from 1 to v. l left of entire strip; r to right. ql/qr tail points.
    ql=min(ql,l,(v-L+1)//2)
    qr=min(qr,r,(v-L+1)//2)
    ll=min(l,v-qr+2-L)
    rr=min(r,v-ql+2-L)
    if ll<ql or rr<qr or ql+qr==0:return 0
    return min(z+min(t,ql)*min(v+1-t,rr)+min(t,ll)*min(v+1-t,qr)-min(t,ql)*min(v+1-t,qr)
               for t,z in enumerate(pen(v,L),1))
@lru_cache(140000)
def terms(n,L,a,t,r,s,i,z,x,used,Q):
    o=n+1-a-t
    w=(o+x)*(n-2-used)-comb(o+x,2)+z-x*(a-i)
    b=w+few(n,L,a,t,i,z,x)
    if not x and Q:
        u=a-i;v=t+i
        if 2*(Q-i)>max(u,v)+o-1:
            corner=(a-Q)*(t-Q)
            reflect=0
            if L==4 and o:
                reflect=min(corner,min(o,max(0,u-v))*(t-Q)+min(o,max(0,v-u))*(a-Q))
            b=min(b,w+z-2*corner+reflect+few(n,L,a,t,i,0,0))
    applied=0
    if o+x:
        # left end of whole strip is p-r. right end p+s
        ell=a-i-1;rho=t+i-1
        assert ell+rho+o+1==n
        applied=min(cap((n+1)//2,L)-cap(1+(ell+left)//2+(rho+o-left)//2,L)+pay(1+(ell+left)//2+(rho+o-left)//2,L,
                         (ell+left)//2-(r-i)//2,(rho+o-left)//2-(s+i)//2,
                         (ell+left)//2-ell//2,(rho+o-left)//2-(rho-x)//2)
                         for left in range(o+1))
    return 2*min(w,b//2),min(2*w,b-applied)
@lru_cache(210000)
def priced(n,L,A,T,z,r,s,p,q,Q):
    corner=(A-Q)*(T-Q) if Q else 0
    if min(A-r,T-s)**2<=z:return 10**12
    def col(a,b,k,j,opp,l,i):
        d=a-i
        x=min(j,z//d)
        if Q:x=min(x,(z-corner)//(Q-i))
        u=v=-10**9
        for w in range(x+1):
            c,b1=terms(n,L,a,b,k,opp,i,z,w,i+min(opp,i-1+l)if i else 0,Q)
            if i and Q:
                prev=min(opp,i-1+l)
                J=Q+p//i
                if J<b-w:
                    g=(J-prev)*(n+1-a-b+w)+z-w*d-(a-Q)*max(0,b-1-J-w)
                    c=min(c,2*g)
                    b1=min(b1,2*g)
            u=max(u,q*c-2*p*w)
            v=max(v,q*b1-2*p*w)
        return u,max(0,u-v)
    c0=col(A,T,r,0,s,0,0)
    def calc(x,y):
        tot=c0[0];delta=[[c0[1]],[]]
        for k,side in ((r,0),(s,1)):
            for j in range(1,k+1):
                u,v=col(T,A,s,y,r,1,j)if side else col(A,T,r,x,s,0,j)
                tot+=u
                delta[j%2].append(v)
        return (tot-min(sum(sorted(d,reverse=True)[:2])for d in delta))//2
    if not r:return calc(0,z//(T-s))
    return max(calc(x,(z-(A-r)*x)//(T-s-x))for x in range(z//(A-r)+1))
@lru_cache(120000)
def tail(o,e,Q,m,H):
 if o<3 or H<=0:return H*o
 gmax=min(2*Q-2,Q-1+e//(Q-1))
 x=max(0,min(gmax-m-1,Q-2+H//(Q-1)))
 if x>=H:return H*o
 # For g≥2 a residue contains at most 2+floor((o-2)/g) exterior positions.
 p=max((o+1)//2,2+(o-2)//(m+2))
 return min(H*o,x*o+(H-x)*p)
@lru_cache(100000)
def rain(n,L,o,z,e,a):
 if o>25 or n+1-o<2*a or a-isqrt(z)<=isqrt(e):return 10**10
 best=0
 for Q in range(a-isqrt(z),a+1):
    R=a-Q
    corner=R*(n+1-o-a-Q)
    if corner>z:continue
    mmax=2*Q-ceiling(4*(Q*Q-e))
    if mmax>=Q-1 or mmax>12:return 10**10
    for m in range(mmax+1):
      for r in range(m//2+1):
        s=m-r
        H=e-m*Q+r*s
        if H<0:continue
        d=a-1-s
        if d*d<=z:return 10**10
        b=Q-1-s
        w=max((priced(n,L,A,T,z,r,s,H,b,Q if R else 0)+H*(z-U))//b
           for A in range(a,n+2-o-a)for T in [n+1-o-A]for U in [(A-Q)*(T-Q) if R else 0]if U<=z)
        best=max(best,w+tail(o,e,Q,m,H))
 return best
@lru_cache(200000)
def cross(n,L,o,z,e,a):
 best=rain(n,L,o,z,e,a)
 if o>25 or n+1-o<2*a or a-isqrt(z)<=isqrt(e):return best
 for Q in range(a-1,a-isqrt(z),-1):
    R=a-Q
    if R*(a*Q-e)<=z*Q:continue
    mmax=2*Q-ceiling(4*(Q*Q-e))
    if mmax>=Q-1 or mmax>12:continue
    local=0
    for m in range(mmax+1):
      for r in range(m//2+1):
        s=m-r
        H=e-m*Q+r*s
        if H<0:continue
        b=Q-1-s
        if (a-s)**2<=z:
            local=10**10; break
        w=max(priced(n,L,A,n+1-o-A,z,r,s,H,b,0) for A in range(a,n+2-o-a))
        v=max(z*H,2*z*H-ceiling(4*z*H*H*R*R))
        local=max(local,(w+v)//b+tail(o,e,Q,m,H))
        if local>=best:break
      if local>=best:break
    best=min(best,local)
 return best


