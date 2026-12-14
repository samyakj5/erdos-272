"""Certificate for h=k=11. Use with assertions enabled."""
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from functools import cache,lru_cache
from collections import Counter
from math import comb
from age import goal,M,m,shortfall,triple
from compact import charge11
from charge12 import charge12
from capacity import width,virtual,missing,pool,row
from newfees import saving
from tax11 import lift,tax
from match11 import clip,descent,packing,INF

@cache
def cases(n,a):
    return [(clip(n,a),n-2 if a<11 else 0,INF)]
@lru_cache(50000)
def price(n,D,w):
    return row(n,11,D,w)-saving(n,11,11)
@lru_cache(100000)
def covered(n,A,s,w):
    x=comb(w,3)-missing(w,m(w)-A-s)
    return x+max(0,virtual(n)-min(pool(w),x*7//40))

def check(n,d,D,spacing,full):
    base=goal(n)-M(n)+d+1
    A=m(n)-D
    b=charge11(n,D,11)
    g=charge12(n,D,11)
    for a in range(2,12):
        unit=triple(1)[max(3,a)][1]
        short=sum(range(3,11))-sum(i-1 for i in range(max(a,3),11)) if A>10*(n+1) else 0
        for ceiling,nr,ng in cases(n,a):
            def rho(t):return max(shortfall(n,11,a,t)[0],shortfall(n,11,11,t)[0]-max(1,t)*ng)
            target=2*(base+rho(0))-nr
            slack=b+(80-unit)*nr-rho(80)-80*base
            charge=94*base-g-(94-unit)*nr+rho(94)
            for lo in (range(width(A+short),n+1,spacing) if A else [n]):
                hi=min(n,lo+spacing-1)
                W=price(n,D,hi)
                T=target-W
                if T>ceiling:continue
                v=comb(n,3)-virtual(n)
                if A:v=min(v,comb(n,3)-min(covered(n,A,short,w) for w in range(lo,hi+1)))
                p=slack+v+35*W
                if p<0:continue
                q=charge-v-49*W
                def finished(T,p,q):
                    if T>ceiling or p<0:return True
                    if descent(n,T,9)<q or descent(n,T,10)-10*W<q:return True
                    if q>0 and 14*packing(n,T,a,p)<q:return True
                    return False
                if finished(T,p,q):continue
                if full:
                    delta=tax(n,A,lo,hi,short,T)
                    if finished(T+2*delta,p-61*delta,q+75*delta):continue
                else:delta=0
                return a,lo,hi,T,p,q,delta
    return None

def trial(n):
    assert 169<=n<=193
    marks=Counter()
    work=[(d,min(d+249,m(n))) for d in range(0,m(n)+1,250)]
    unresolved=[]
    while work:
        d,D=work.pop()
        gap=D-d
        coarse=gap>=32
        spacing=11 if coarse else 5 if gap>=9 else 2 if gap else 1
        z=check(n,d,D,spacing,not coarse)
        marks[spacing]+=1
        if z is None:continue
        if gap:
            u=(d+D)//2
            work.extend(((d,u),(u+1,D)))
        else:
            unresolved.append((d,*z))
            if len(unresolved)>=6:break
    if unresolved:print('Survivors',n,dict(marks),unresolved,flush=True)
    else:print('Passed',n,sum(marks.values()),dict(marks),flush=True)
    return not unresolved

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Keep assertions enabled')
    assert lift()
    start,end=map(int,sys.argv[1:])
    assert start<=end
    results=[trial(n)for n in range(start,end+1)]
    assert all(results)
