from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'pairs'))
from below import lower
from strong import goal,M,m,one_label
from math import comb

def high(n):
    return next(v for u,v in [(159,32),(169,30),(179,26),(199,25),(209,23),(219,22),(226,21),(247,20),(299,19)] if n<=u)

from plus import star,Geometry,Improved,Geo,regloss
import sharp
from functools import cache
@cache
def pair(n,k,t):
    # Bound J_t(g) on a common board of size 300.
    return star(300,t,k)-k*(300-n)

def small(n,k,h):
    q=goal(n)-M(n)+regloss(n,n,k)
    def twice(j):
        a=k-j
        return ((k*(j-1)+h)*(n-2)-comb(h,2)-(j-1)*comb(k,2)-k*comb(j,2)
                + a*a*(n-2-a-j+1))
    T=max(twice(j) for j in range(1,k))
    if T<=q:return True
    if h==k:return False
    r=comb(n-1,2)-comb(n-1-h,2)
    a=k-1
    U=a*a*(n-2-a)
    if U<=max(n-1,q-r):return True
    L=lower(n,h) if (n//5*5+3)//(h-1)<=21 else 0
    if U<=L:return True
    X=Improved(n,n,k,k,h,h,True)
    cap=T
    for _ in range(12):
        d=min(U+r-q-1,cap-q-1,m(n))
        if d<0:return True
        w=0
        old=U,cap
        for t in range(2,min(5,(h-2)//3+1)+1):
            G=Geo(4*(d+3)+1).tighten(n,n)
            m0=Geometry(X,G,0).near(t-1)
            if t==2 and h>=6:m0=min(m0,one_label(n,h,d))
            w+=m0
            U=min(U,(a*pair(n,a,t)-a*a*(a+1)//2+w)//t)
        if U<=max(n-1,q-r,L):return True
        Y=Improved(n,n,k,k,k,h,False)
        w=0
        for t in range(2,min(5,(k-2)//3+1)+1):
            G=Geo(4*(d+3)+1).tighten(n,n)
            m0=Geometry(Y,G,0).near(t-1)
            if t==2 and k>=6:m0=min(m0,one_label(n,k,d))
            w+=m0
            cap=min(cap,(T+(k-1)*(pair(n,k,t)-pair(n,k,1))+pair(n,h,t)-pair(n,h,1)+w)//t+n-2)
        if cap<=q:return True
        if (U,cap)==old:return False
    return False
if __name__=='__main__':
 if not __debug__:raise RuntimeError('Assertions required')
 for k,start in ((2,150),(3,150),(4,182),(5,244)):
    for n in range(start,300):
        for h in range(k,high(n)):
            assert small(n,k,h),(n,k,h)
    print(start,'to 299, k =',k,'passed',flush=True)
