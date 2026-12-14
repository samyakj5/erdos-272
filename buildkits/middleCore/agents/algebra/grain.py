"""Two-way bounds on the paid residue of an anchored pair."""
from functools import cache,lru_cache
from math import gcd
from limb import groups,rebate,adjust
from math import comb,isqrt
from seafoam import premium
@cache
def phi(j):
    return sum(gcd(t,j)==1 for t in range(1,j+1))
@cache
def width(candidates):
    if not candidates:return 0
    x,*others=candidates
    return max(width(tuple(others)),1+width(tuple(y for y in others if gcd(x,y)==1)))
@cache
def chains(v):
    out=[(v,)]
    for d in range(2,v):
        if v%d==0:out.extend((*L,v)for L in chains(d))
    return out
@cache
def items(N,t,k,x):
    tab={}
    size=k-t+1
    for g in range(2,N-x):
        def reach(h):
            d=g//h
            return min(t,x//d)+min(t,(N-1-x-g)//d)
        for grp,bd,sz in groups(g):
            if not grp:continue
            U=grp[0][1]
            if sum(len(ps)==1 and u==ps[0]for u,d,ps in U)<2:continue
            step=(1<<g)+sum(1<<d for u,d,ps in U)
            bill=bd*t-sz-adjust(g,t,N,grp)
            for h,L in grp:
                r=min(2*t,(N-1-g)//(g//h))
                bill+=sum(len(ps)==1 and u//h==ps[0] for u,d,ps in L)*r-rebate(h,t,r)
            lower=bd*t-sz
            for h,L in grp:
                r=reach(h)
                lower+=sum(len(ps)==1 and u//h==ps[0] for u,d,ps in L)*r-rebate(h,t,r)
            bill=min(bill,lower)
            least=max(2+sz,size+(size+1)//3)
            slots={u:max(least,size+sum(phi(v) for v,e,qs in U if u%v))
                for u,d,ps in U if 1+x//d+(N-1-x)//d>=size}
            best=-1000000
            for v in {least,*slots.values()}:
                if v>N:continue
                raw=bd*t
                for h,L in grp:
                    r=reach(h)
                    raw+=r*width(tuple(u//h for u,d,ps in L if slots.get(u,N+1)<=v))
                best=max(best,raw-v+2)
            active=tuple(slots.keys())
            cap=bd*t+2-least
            while active:
                def trial(v):
                    interior=sum(phi(u)for u,d,ps in U if v%u)
                    cost=100000
                    for path in chains(v):
                        amt=bd*t+t-k+2-interior
                        for h,L in grp:
                            r=reach(h)
                            amt+=r*width(tuple(u//h for u,d,ps in L if u in active and u not in path))
                        cost=min(cost,amt)
                    return cost
                value,v=min((trial(v),v)for v in active)
                cap=max(cap,value)
                if cap>=min(bill,best):break
                active=tuple(u for u in active if u!=v)
            b=min(bill,best,cap)+k-2-t
            if b>0:tab[step]=max(b,tab.get(step,0))
    return tuple(sorted(tab.items()))
@lru_cache(120000)
def cover(n,m,o,z,x,g):
    # x<y on the board, J has minimum arm m and at most o exterior terms.
    y=x+g
    a=min(x-o+1,m)
    b=min(n-y-o,m)
    if min(a,b)<=0:return n
    v=n-g-1
    if y<m or x>=n-m:v=min(v,n-m)
    if a*b>z:
        a,b=sorted((a,b))
        R=z//a if z<=a*(b-a) else a+b-1-isqrt(4*(a*b-z)-1)
        v=min(v,o+R)
    return premium(n,g)[v]

@lru_cache(30000)
def direction(n,m,o,z,x):
    q=7
    opts=[]
    for s,p in items(n,2,7,x):
        r=cover(n,m,o,z,x,s.bit_length()-1)
        d=min(p,r-(n-5-10))
        if d>0:opts.append((s,d))
    return fee(tuple(opts))
@lru_cache(80000)
def fee(opts):
    if not opts:return (0,)*8
    s,p=opts[-1]
    a=fee(opts[:-1])
    b=fee(tuple((t,q)for t,q in opts[:-1] if not t&s))
    return (0,)+tuple(max(a[j],p+b[j-1])for j in range(1,8))
@cache
def charges(n,m,o,z):
    both=[0]*8;one=[0]*8
    for x in range((n+1)//2):
        a=direction(n,m,o,z,x)
        b=direction(n,m,o,z,n-1-x)
        for j in range(1,8):
            one[j]=max(one[j],a[j],b[j])
            both[j]=max(both[j],max(a[t]+b[j-t]for t in range(j+1)))
    return tuple(both),tuple(one)
@cache
def clipped(n,m,o,z,short):
    rate,one=charges(n,m,o,z)
    C=lambda q:q*(n-5)-comb(q,2)+rate[q]
    def hit(j):return j*C(7)-7*comb(j,2)
    def product(j,a,b):
        value=min(a*C(b)-b*(a*j+comb(a,2)), b*C(a)-a*(b*j+comb(b,2)))
        if a==b:value-=rate[b]-one[b]
        return value
    opts=[]
    for j in range(3,6):
        for u,w in ([(6,7),(7,6)]if short else [(7,7)]):
            for b in range(int(u<7 or not short),j):
                v=hit(b)+(j-b)*C(w-b)-(w-b)*(comb(j,2)-comb(b,2))
                opts.append(v+product(j,u-j,7-j))
    for j in range(1,5):
        a=6-j
        opts.append(hit(j)+product(j,a,a)+2*(C(1)-6))
    return max(opts)
