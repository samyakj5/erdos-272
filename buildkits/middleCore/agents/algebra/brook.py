"""Strip roots and two opposed partners from an avoider."""
from timber import *
import blade
from center import capray, widthc
from gappair import lowQ, gaprates

@cache
def cap(a,o,z,m,x):
    # A covered pair with first point in the strips, second up to x beyond.
    d=a-m-x
    if d<=0 or d*d<=z:return INF
    return (o+2*d-ceilroot(4*(d*d-z)))*capray(m+x)

@cache
def roots(M,k,t,m,a,o,z,h):
    r=m+1
    def gross(q):return r*cut(M,t,q)-q*comb(r,2)
    inside=cap(a,o,z,m,0)
    one=gross(k-1)+inside
    two=gross(k-2)+2*r*inside
    if not h:return max(one,two)
    def single(x):
        d=a-m-x
        if d<=0 or d*d<=z:return INF
        w=sum(widthc(g)+1 for g in range(x,x+m+1))
        return (o+2*d-ceilroot(4*(d*d-z)))*w
    zero=0
    for u in range(1,isqrt(h)+1):
        first=single(u)
        last=r*cap(a,o,z,m,h//u)
        zero=max(zero,min(gross(k-1)+first,gross(k-2)+first+last))
    return max(one,two,zero)

@cache
def reach(x,y,z,e):
    q=x-1
    while q>0 and q*q>e and (x-q)*(y*q-e)<=q*z:
        q-=1
    return q+1 if q>0 and q*q>e else 0

@cache
def edgeslots(x,y,z,e):
    a=reach(x,y,z,e)
    b=reach(y,x,z,e)
    if not min(a,b):return ()
    vals=[]
    for m in range(a+b-1):
        # maximize e-r*b-s*a+r*s on r+s=m
        r=max(0,min(m,(m+a-b)//2))
        h=e-r*b-(m-r)*a+r*(m-r)
        if h<0:break
        vals.append(h)
    return tuple(vals)
def gaprates(M,L,t,a,b,o,z,e,Q,special=True,dbg=False):
    # All anchor gaps from 2 through 2Q-2. At least one term left and one right.
    ret=[]
    q=reach(a,b,z,e);r=reach(b,a,z,e)
    for g in range(2,min(M,2*Q-1)):
        l=max(1,g+1-Q)
        if l*(g-l)>e:break
        u=g//2
        if u*(g-u)>e:
            u=(g-ceilroot(g*g-4*e))//2
        h=min(g+1-2*l,2*(u-l+1))
        ell=max(1,L-1-(M-1)//g)
        low=max(1,g+1-r)
        high=min(g-1,q-1)
        if low>high:break
        h=min(h,high-low+1)
        y=min(a-high,b-g+low)
        x=a+b-g-y
        prod=x*y
        if prod>z:
            v=x+y-ceilroot(4*(prod-z))
        else:v=M
        D=min(M-1-g,o+v)
        raw=min(D,t*(D//ell))
        if special and y>g and prod>=2*z:
            n=max(4,2+(M-1-y)//g)
            short=max(0,L-n)
            if short>0:raw=min(raw,(t*o)//min(t,short))
        cap=min(raw,t*((D+2*g-2)//g+isqrt(D)))
        ret.append((g,h,raw,cap,D))
        if dbg:print('     gap',g,h,raw,cap,D)
    return ret
@lru_cache(100000)
def gapbound(M,L,t,a,b,o,z,e,special=True):
    Q=max(reach(a,b,z,e),reach(b,a,z,e))
    if Q<=0:return ()
    rates=gaprates(M,L,t,a,b,o,z,e,Q,special)
    R=edgeslots(a,b,z,e)
    ans=[]
    for m,h in enumerate(R):
        pairs=[]
        for g,c,raw,cap,D in rates[m:]:
            count=min(c,g-1-m)
            pairs.append((raw,1))
            if count>1:pairs.append((cap,count-1))
        b=0
        for p,i in sorted(pairs,reverse=True):
            b+=min(h,i)*p
            h-=i
            if h<=0:break
        ans.append(b)
    return tuple(ans)
@cache
def armvalue(d,D,z,h):
    if min(d,D)<=0 or min(d,D)**2<=z:return INF
    if d>D:d,D=D,d
    if d*(D-d)>=z:return h*z//d
    return h*(d+D)-ceilroot(4*h*h*(d*D-z))

@lru_cache(120000)
def average(a,b,z,h):
    if not h:return 0
    L=max(1,(isqrt((a-b)**2+4*h)+a-b)//2)
    best=INF
    for i in range(max(1,L-2),L+3):
        j=h//(i+1)
        v=max(armvalue(a-i,b-1,z,h),armvalue(b-j,a-i-1,z,h)if j else 0)
        w=max(armvalue(b-j,a-1,z,h)if j else 0,armvalue(a-i,b-j-1,z,h))
        best=min(best,v,w)
    return best
@lru_cache(300000)
def inner_data(a,b,o,z,e,mid):
    ret=[]
    for m,h in enumerate(edgeslots(a,b,z,e)):
        d=a-1-m-isqrt(h)
        if not h:v=0
        elif d>0 and d*d>z:v=h*(o+2*d)-isqrt(4*h*h*(d*d-z))
        elif a>m+1:v=h*o+2*h*z//(a-1-m)
        else:return ()
        v=min(v,o*h+average(a-m,b-m,z,h))
        d=a-max(m,mid)
        cap=INF
        if d>0 and d*d>z:
            cap=(o+2*d-ceilroot(4*(d*d-z)))*capray(m+mid)
        ret.append((m,v,cap))
    return tuple(ret)

original_skyline=blade.skyline
@lru_cache(160000)
def sky(B,G):
    if B.K!=B.H or B.K!=B.V or B.K!=8:return original_skyline(B,G)
    X=Geometry(B,G)
    k=B.K;M=B.M;L=B.lower();a=min(X.A,X.T)
    o,z,e=G.hi,G.hz,G.he
    b=max(X.A,X.T)
    E=inner_data(a,b,o,z,e,X.mid)
    if not E:return INF
    slots=edgeslots(a,b,z,e)
    best=[INF]*len(E)
    w=0
    for t in range(1,min(3,(L-2)//3+1)+1):
        w+=X.near(t-1)
        U=cut(M,t,k)
        rates=gapbound(M,L,t,a,b,o,z,e)
        for m,area,c in E:
            base=(m+1)*(U-max(0,M-k-1-c))-(k-1)*comb(min(m,2*M//25)+1,2)
            h=slots[m]
            if m<=8:
                y=roots(M,k,t,m,a,o,z,h)
                base=min(base,y)
            val=(base+min(area,rates[m])+w)//t
            best[m]=min(best[m],val)
        if max(best)<=(G.minimum(B.N)+B.budget4())//4:break
    return max(best)
blade.skyline=sky
