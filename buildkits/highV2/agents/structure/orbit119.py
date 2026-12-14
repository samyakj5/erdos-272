"""Endpoint and clipped-count verifier, 80..119 and 11<=h<=61."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from age import *
from price97 import QSTAR,surcharge
from compact import charge11
from charge12 import charge12
from charge13 import charge13
from boost119 import scaled,table
from oriented119 import lower
from functools import lru_cache
for kk in range(18,62):
    QNEW[kk]=min(triple(3)[kk][3],2*comb(kk-2,2)-2)
def charge(n,D,h):
    if h==11:return charge11(n,D,h)
    if h==12:return charge12(n,D,h)
    if h==13:return charge13(n,D,h)
    return surge119.charge(n,D,h)
import surge119
from newfees import saving
from toll import tolls
from mixedslots import fees
from capacity import row,starcap,width,packages
from pinned import row2,packages2

def refined(n,h):
    return n<=90
def buckets(n,h,D):
    return packages2(n,h,D,3) if refined(n,h) else packages(n,h,D,12)
def bounds(n,h,D,i):
    if D==m(n):return 0,n
    spacing=3 if refined(n,h) else 12
    lo=width(m(n)-D)+spacing*i
    return lo,min(n,lo+spacing-1)


@lru_cache(5000)
def stock(n,h,k,D):
    def cost(i):
        if k<5:return 10**9
        lo,hi=bounds(n,h,D,i)
        if refined(n,h):return row2(n,k,D,lo,hi)-fees(n,h,k)
        return row(n,k,D,hi)-fees(n,h,k)
    return [(w,v,cost(i)) for i,(w,v) in enumerate(buckets(n,h,D))]
from typing import NamedTuple

class Alternative(NamedTuple):
    l:int         # price threshold for rooted rows
    nr:int        # maximum rooted crooked rows below l
    nc:int        # maximum rooted cost-one rows below l
    short:int     # maximum regular rows of step >= 2 below k
    reg:int       # maximum regular rows of step >= 2 at k
    raw:int
    wtd:int
    star:bool

INF=10**9
from residual import discount
@cache
def alternatives(n,h,k,a):
    base=tolls(n,2)
    r=max(0,discount(n,h)-2)
    F=[min(p,-i*r)for i,p in enumerate(base)] if r else base
    assert n-1-2*(k-1)>=r+2
    def one(u,t):
        raw=u*t*(2*n-4-u-t)//2
        return raw,raw+u*F[t]
    def pair(u,v,j,first=None):
        s=j-1
        t=k-1 if first is None else first
        b=u-j; z=v-j
        raw=s*t*(2*n-4-s-t)//2 + b*z*(2*n-4-2*s-b-z)//2
        return raw,raw+s*F[t]+b*F[z]
    def many(data):
        return tuple(map(max,zip(*data)))
    def opt(u,v,j0,j1,first=None):
        return many([pair(u,v,j,first) for j in range(j0,j1+1)])
    def misses(value,m):
        return value[0]+m*(n-3),value[1]+m*(n-3+F[1])
    first=one(a-int(a<h),k-int(k<h))
    ans=[]
    def add(l,nr,short,upper=first,nc=None,reg=INF,star=False):
        if nc is None:nc=nr
        ans.append(Alternative(l,nr,nc,short,reg,*map(min,zip(first,upper)),star))
    if k==h and a in (k-2,k-1):
        add(k,1,1)
        # Two distinct short rows exist, including one of size a.
        if a==k-1:
            add(k,n-2,INF,opt(a,a,2,a-2,h))
            add(k,k,k,pair(a,a,a-1,h))
            add(k,n-a+1,2,pair(a,a,a-1,h))
        else:
            add(k,n-2,INF,opt(a,k-1,2,a-1,h))
            # Every short row contains the same a-row.
            add(k,n-2,3)
        return ans
    if k==h or k<5 or a<k-2 or (k<=6 and a==k-2):
        add(k,n-2 if a<k else 0,INF)
        return ans
    # X actual of size k−2, or intersection of two k−1 rows
    if k<=6 and a==k-1:
        add(k,n-2,INF,opt(a,a,2,a-1))
    if k>=7 and a in (k-2,k-1):
        u=k-2
        miss=int(a>u)
        if miss:add(k,n-2,INF,opt(a,a,2,k-3)) # two a rows meeting in less than k−2
        strong=many([opt(u,k,2,u-1),opt(k,k,4,k-1,u-1)])
        add(k,n-2,INF,misses(strong,miss))
        # All size <k rows contain X. Other k rows meet pairwise in at most three.
        bound=comb(n-u,2)//(comb(k-1,2)-3*(k-1)//2)
        add(k+1,n-2+bound,3,misses(one(u-1,k-1),miss),
            n-2+2*((n-1)//(k-2)),3+2*((n-1)//(k-1)))
        if not miss:return ans
    # Now a=k−1 with a unique such row or a=k
    b=int(a<k)
    alt1=opt(k,k,3,k-2)
    alt2=misses(opt(k-1,k,2,k-2),1)
    alt3=misses(pair(k-1,k-1,1),2)
    add(k,b,b,many([alt1,alt2,alt3]))
    # At least one intersection size two, otherwise rank case below.
    kt=max(comb(n-1,2)//comb(k-1,2),n-2+comb(n-k+1,2)//comb(k-1,2))
    add(k+1,kt+b,b,pair(k,k,2),n-2+2*((n-1)//(k-2))+b,2+2*((n-1)//(k-1)),True)
    if a==k:
        single=max(k+1,(n-1)//(k-1))
        add(k+1,single,0,reg=min(single,2*((n-1)//(k-1))))
        add(k+1,n,0,misses(pair(k-1,k,1),1),reg=2*((n-1)//(k-1)))
    else:
        add(k+1,n+1,1,reg=2*((n-1)//(k-1)))
    return ans
def caplabels(n,h,w):
    L=h-1
    if 3*L>=n+5:
        return min(w,2*n-2*L+1)
    return w
def trial(n,h,step):
    assert 80<=n<=119 and 11<=h<=61 and step>0
    q=QSTAR[h] if h<=13 else QNEW[h];s=min(q,bnd(n,2)-2)
    R=comb(n-1,2)-comb(n-1-h,2)
    J=goal(n)-M(n)-R
    L=max(n-1,lower(n,h))
    assert q>=s>0
    groups=defaultdict(list)
    fee=tolls(n,2)[h]
    lam=q-comb(h-1,2)
    if refined(n,h):step=16 if (n,h)==(81,28) else 112
    work=[(d,min(m(n),d+step-1)) for d in range(0,m(n)+1,step)]
    for d,D in work:
        unresolved=[]
        packs=buckets(n,h,D)
        save=saving(n,h,h)
        W=caplabels(n,h,max(w for w,v in packs)-save)
        gap=charge(n,D,h)
        cost=lam*W+gap
        if medium.uncovered(n,m(n)-D)+cost<q*(L+1):continue
        B=max(v+lam*caplabels(n,h,w-save) for w,v in packs)+gap
        for k in range(3,7):
            def thresholds(v,a,kk,nr):
                p=triple(1)[kk][1]
                p2=min(triple(2)[kk][2],comb(kk-1,2)-(kk-1)//2)
                assert 1<=p<s
                r0=triple(1)[max(3,a)][1]
                charges=[(p,0)]
                if p<p2<v:charges.append((p2,medium.surcharge(n,kk,m(n)-D,p2)))
                return [(r,e-(q-v)*(L+1)-v*(J+d+1)-r*R+(r-r0)*nr) for r,e in charges]
            results=[]
            for a in range(2,k+1):
              for kk,nr,nc,short,reg,raw,wtd,star in alternatives(n,h,k,a):
                cap=min(raw,(wtd+W)//2)
                def capshort(v):
                    rho,ret=shortfall(n,k,a,v)
                    mx=short*max(1,v)
                    if ret>mx:rho,ret=rho+ret-mx,mx
                    if kk==k+1:
                        rho2=shortfall(n,kk,kk,v)[0]-reg*max(1,v)-ret
                        rho=max(rho,rho2)
                    return rho,ret
                delta=capshort(0)[0]
                need=J+d+1+delta
                if cap<max(L+1,need):continue
                tests=[]
                for v in [q,s]:
                    lb,reb=capshort(v)
                    costs=thresholds(v,a,kk,nr)
                    if any(B+z<lb for r,z in costs):break
                    tests.append((v,lb,reb,costs))
                if len(tests)<2:continue
                for i,(w,b,wk) in enumerate(stock(n,h,kk,D)):
                    w=caplabels(n,h,w-save)
                    if kk>=5:wk-=max(0,saving(n,h,kk)-fees(n,h,kk))
                    u=wk-R+fee+nc
                    if star:
                        ww=bounds(n,h,D,i)[1]
                        u-=max(0,n-2-starcap(n,k,D,ww))
                    cap=min(raw,(wtd+w)//2)
                    if cap<max(L+1,need) or wtd+u<2*need:continue
                    cm=min(R,cap-need)
                    line=[]
                    for v,lb,reb,costs in tests:
                        terms=[(v*(cap-J-d-1),0),(v*((wtd+u)//2-J-d-1),v)]
                        if kk==h and v==q:
                            expense=(q-triple(1)[max(3,a)][1])*nr
                            terms.append((b+gap+lam*w+expense-q*(J+d+R+1),q))
                        for r,z in costs:
                            terms.extend([(b+gap+z+lam*w,r),(b+gap+z+lam*u,r+2*lam)])
                        for t,y in terms:
                            if y<v:cm=min(cm,(t-lb)//(v-y))
                        line.append((v,lb,reb,terms))
                    if cm<0:continue
                    outcome=[]
                    for v,lb,reb,terms in line:
                        val=min(t+y*cm for t,y in terms)
                        if val<lb+v*cm:break
                        outcome.append(val+reb+1)
                    if len(outcome)==2:results.append(outcome)
            if results:
                unresolved.append((k,d,D,*map(max,zip(*results))))
        if unresolved:
            if D-d>=(2 if (n,h)==(81,28) else 7 if refined(n,h) else 35):
                z=(d+D)//2
                work.extend(((d,z),(z+1,D)))
            else:
                for k,*datum in unresolved:groups[k].append(datum)
    if not groups:
        print('No remaining targets',n,h,step,len(work),file=sys.stderr,flush=True)
    for k,rows in groups.items():
        print('start',n,h,q,s,0,m(n),k)
        for hdr in sorted(rows):print('box',*hdr)
        print('end',flush=True)
if __name__=='__main__':
 if len(sys.argv)==1:raise ValueError('Give at least one range')
 for z in sys.argv[1:]:
    n0,n1,h0,h1,step=map(int,z.split(','))
    assert n0<=n1 and h0<=h1
    for n in range(n0,n1+1):
        for h in range(h0,min(h1,n//2+1)+1):trial(n,h,step)
