"""Downward descent at k=5,6 on boards 200..299. Standard library only.

Run with python3 -IB scalar.py. Inputs, arithmetic and coverage are explicit.
The uniform fee 7 is checked from the divisor formula in the adjacent fee.py.
"""
from functools import lru_cache
from math import comb, isqrt
from pathlib import Path
import runpy

def ceilroot(t):
    assert t>0
    return 1+isqrt(t-1)

def B(n):
    return comb(n,2)+(n+3)//4

def grid(n,d):
    return 1+(n-1)//d

def ordinary(n):
    return (n+1)**2//4-3

@lru_cache(None)
def regular(n,L):
    # Ordinary length >= 3 and nonordinary length >= L.
    def intervals(b):
        if b<L:
            return 0
        if 2*L<=b+2:
            return (b+1)**2//4-comb(L,2)
        return comb(b-L+2,2)
    return ordinary(n)+sum(intervals(grid(n,d)) for d in range(2,(n-1)//(L-1)+1))

def C(n,t,r):
    assert t in (1,2)
    return r*(n-2+7*(t-1))-comb(r,2)

@lru_cache(None)
def labels(n,h,m,D,rooted=False):
    """One extra position. When rooted, all chosen cores contain a fixed point."""
    L=m-1
    A=ordinary(n)-D
    assert L>=4 and 0<A<=ordinary(n)
    O=n+1-ceilroot(4*(A+3))
    total=0
    for d in range(1,(n-1)//(L-1)+1):
        b=grid(n,d)
        v=b//(L-1)
        j=(b-1)//(L-1)
        a=min(2,v)
        required=L-1 if d==1 else min((L-3)*d+1,max((L-4)*d+2,n+1-(L-1)*d))
        eligible=n
        if required>O:
            eligible=min(eligible,O+2*D//(required-O))
        if 4*d<=n+1 and A>2*d*(n+1-2*d):
            eligible=min(eligible,n+2-2*d-ceilroot(4*(A-d*(n+1)+d*d)))
        assert 0<=eligible<=n
        total+=a*eligible
        if rooted:
            continue
        extra=0 if j<=2 else 10+max(j-2,8*int(j>=4))
        if d>1:
            extra=max(3*v,extra+v-a+max(a+v,min(2*h,min(h,d-1)*j+v-j)))
        total+=extra
    return total

def alternatives(n,k,h):
    # witness sizes, possible intersections, measured length, reserve
    yield k-2,k,range(1,k-2),k,n+18
    yield k-1,k,range(1,k-1),k,1
    yield k-1,k-1,range(2,k-1),k,n+18
    yield k,k,range(2,k-1),k,0
    yield k,k,[1],k+1,k*(k-1)+1 if h==k else h
    yield k,k,[k-1],k+1,n

def descend(n,k,h,u,v,overlaps,L,reserve):
    r=k-1 if h>k else k
    def rest(t,j):
        a=u-j
        b=v-j
        assert j>=1 and a>=1 and b>=1 and u+v<=n-1 and h<=n-1
        return ((j-1)*C(n,t,r)-r*comb(j,2)
                +a*C(n,t,b)-b*(a*j+comb(a,2)))
    root1,root2=C(n,1,h),C(n,2,h)
    T1,T2=(max(rest(t,j) for j in overlaps) for t in (1,2))
    Q=B(n)-regular(n,L)-reserve
    x=root1+T1
    for steps in range(21):
        D=x-Q-1
        if D<0:
            return steps,Q-x
        assert steps<20, (n,k,h,u,v,L,reserve,D)
        updated=(root2+T2+labels(n,h,L,D))//2
        if h>k:
            assert h>=L
            rooted=min(root1,(root2+labels(n,h,L,D,True))//2)
            avoiding=min(T1,(T2+labels(n,h,h,D))//2)
            updated=min(updated,rooted+avoiding)
        assert updated<x, (n,k,h,u,v,L,reserve,D,updated-x)
        x=updated

def audit(start,stop,last_h):
    count=0
    steps=0
    slowest=0
    min_slack=10**9
    for n in range(start,stop+1):
        for k in (5,6):
            for h in range(k,last_h+1):
                tests=list(alternatives(n,k,h))
                assert len(tests)==6
                for test in tests:
                    effort,slack=descend(n,k,h,*test)
                    assert slack>=0
                    count+=1
                    steps+=effort
                    slowest=max(slowest,effort)
                    min_slack=min(min_slack,slack)
        labels.cache_clear()
    assert count==6*(stop-start+1)*(2*last_h-9)
    print('PASS',start,stop,'h<=',last_h,'triples',count//6,'cases',count,
          'steps',steps,'max steps',slowest,'min slack',min_slack)
    return count

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    runpy.run_path(str(Path(__file__).with_name('fee.py')), run_name='__main__')
    cases=sum(audit(*args) for args in [(200,209,11),(210,257,12),(258,299,15)])
    assert cases==6*(130+720+882)
    print('PASS total triples',cases//6,'cases',cases)
