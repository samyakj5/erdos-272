"""A weight computation for four-member families having only odd intersections."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent))
import upper as f,quarks as k
from upper import *
@cache
def exact(H):
    return k.pack(k.shapes(59,H),True)
@cache
def data(H,q,t):
    M=set()
    for m in range(5,H):M.update(shapes(m,2))
    for Y in k.shapes(59,5):
        for c in Y:M.add(tuple(x-c for x in Y))
    v=[]
    for Y in sorted(M):
        d=6*(q-private(Y))-t*sum(1 for _ in missing(set(Y)))
        if d>0:v.append((Y,d))
    g=[sum(1<<j for j,(Z,_)in enumerate(v)if j!=i and isap(set(Y)&set(Z)))
        for i,(Y,_)in enumerate(v)]
    @cache
    def clique(m):
        if not m:return 0
        z=m&-m;i=z.bit_length()-1
        return max(clique(m-z),v[i][1]+clique(m&g[i]))
    return v,clique
@cache
def masks(n,H,q,t,c):
    D,solve=data(H,q,t)
    bank=[]
    for g in range(1,n):
        r=tuple((c+g*Y[0],c+g*Y[-1],i) for i,(Y,_)in enumerate(D)
                if c+g*Y[0]>=0 and c+g*Y[-1]<n)
        if r:bank.append(r)
    return tuple(bank)
def short(n,H,q,t,c,p):
    _,solve=data(H,q,t)
    return sum(solve(sum(1<<i for a,b,i in r if a<=p<=b))for r in masks(n,H,q,t,c))
def table5(b,h,q,t,c,rate):
    unit=rate.denominator
    return tuple(tuple((6*unit*q*int(r-l+1>=5 and (r-l+1>=h or l<=c<=r)),
                       6*rate.numerator*hull(r-l+1)+unit*t*pairs(l,r,c))
                    for r in range(l+1,b)) for l in range(b))
f.column=cache(table5)
def reserve(n,q,t):
    a,b,d=6*q,6*q-12-t,6*q-18-2*t
    vals=[0]*n
    def other(u):
        z=max(vals[u-1],a+vals[u-3])
        if u>=4:z=max(z,a+2*b+vals[u-4])
        for j in range(2,u-1):
            z=max(z,2*a+min(4,j-2)*b+max(0,j-6)*d+vals[u-j-2])
        return z
    for v in range(3,n):vals[v]=other(v)
    # Single star class or single singleton class cannot have common c only.
    best=max(vals[n-1-i]+vals[i]for i in range(3,n-3))
    return max(best,a+2*b)
def single(n,H,two=False):
    q=comb(H-1,2);t=2*(q-6)
    e=price(n,exact(H));M=6*(q*(comb(n,2)+(n+3)//4+1)-net(n)-overlaps(n)-e)
    R=reserve(n,q,t);R1=6*q*((n-1)//3)
    from odd_extra import strong,placement,primary
    lo=[10**10,10**10];visits=0
    for c in range((n+1)//2):
        cap=M-t*(comb(n-1,2)-c//2-(n-1-c)//2-c)
        for p in range(n):
            V=cap-bill(n,H,q,t,c,p)-short(n,H,q,t,c,p)
            x,y=V-R,V-R1
            if x<=0:
                visits+=1
                V2,s=strong(n,c,p,H,q,6*e)
                x=max(x,V2-reserve(n,q,s));y=max(y,V2-R1)
            lo=[min(lo[0],x),min(lo[1],y)]
        placement.cache_clear()
    print('odd',n,H,*lo,visits,flush=True)
    f.column.cache_clear();board.cache_clear();primary.cache_clear();masks.cache_clear()
    return lo
if __name__=='__main__':
    if not __debug__:raise RuntimeError('assertions required')
    for arg in sys.argv[1:]:
        a,b,h=map(int,arg.split(':'))
        assert 22<=a<=b<=59 and 6<=h<=10
        print('table',h,*exact(h),flush=True)
        for n in range(a,b+1):single(n,h)
