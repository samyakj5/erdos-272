"""Two-way bounds on the paid residue of an anchored pair."""
from functools import cache
from math import gcd
from limb import groups,rebate,adjust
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
    return sorted((u,p)for u,p in tab.items() if all(v==u or (v&u)!=v or q<p for v,q in tab.items()))
@cache
def direction(N,t,k,height,x):
    opts=items(N,t,k,x)
    active=[0]*(len(opts)+1)
    for i in range(len(opts)-1,-1,-1):active[i]=active[i+1]|opts[i][0]
    @cache
    def rec(i,used):
        if i==len(opts):return (0,)*(height+1)
        if not used==used&active[i]:return rec(i,used&active[i])
        s,p=opts[i]
        a=rec(i+1,used)
        if s&used:return a
        b=rec(i+1,used|s)
        return (0,)+tuple(max(a[j],p+b[j-1])for j in range(1,height+1))
    return rec(0,0)
@cache
def prices(N,t,k,height,x):
    left=direction(N,t,k,height,N-1-x)
    right=direction(N,t,k,height,x)
    return tuple(max(left[i]+right[q-i]for i in range(q+1))-(k-2-t)*q for q in range(height+1))
@cache
def direct(N,t,k,height=9):
    assert 42<=N<=119 and t==2 and 7<=k<=9
    return tuple(map(max,zip(*(prices(N,t,k,height,x)for x in range((N+1)//2)))))
if __name__=='__main__':
    import sys,trellis
    for n in map(int,sys.argv[1:]):
        for k in [7,8]:
            print(n,k,trellis.direct(n,2,k),direct(n,2,k))
