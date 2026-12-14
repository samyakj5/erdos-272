"""Step-two/step-three projections when the ordinary intervals impose no restrictions."""
from tugboat7 import *
import cyclone7, tidecluster6 as tm, wideopen6 as free
from time import perf_counter
from functools import lru_cache
origin=tm.filtered.__wrapped__
@lru_cache(1000)
def native(n,h,m2,m3):
    old=tm.native;tm.native=free.native
    try:return origin(n,6,1,n,0,10**6,n,m2,m3,7,h,10**6)
    finally:tm.native=old
@lru_cache(30000)
def full(n,h,m2,m3):
    old=tm.filtered
    tm.filtered=lambda *a:native(n,h,m2,m3)
    try:return cyclone7.jointgrid.__wrapped__(n,6,h,0,n,0,0,0,INF,0,1,(m2,m3))
    finally:tm.filtered=old
def check(n,amt,verbose=False):
    B=march.Slender(n,n,7,7,7,7,False,1,False)
    h=7
    G=Geo((n+1)**2,n,n,0,0,0,0,1,1)
    X=Geometry(B,G,2)
    goal=(B.budget4()+G.D)//4-amt
    U=X.near(1)
    def up(x):return min(10000,(x+2)//3*3)
    def block(low,high,other,depth=0):
        if low>high or other<0:return True
        if depth>24:return False
        u=min(U,full(n,h,up(high),up(other)))
        held=[0,0,low,0]+[0]*((n-1)//6-3)
        for _ in range(8):
            req=goal+g+sum(held)
            if c+u<=2*req+1:return True
            z=pinecone.stepcosts(B,G,7,[req,2*req+1-u])
            z=[max(x,y) for x,y in zip(z,held)]
            if z==held:break
            held=z
        p,q=held[2:4]
        excess=(c+u)//2-goal-g-sum(held)-1
        if excess<0 or p>high or q>other:return True
        if verbose:print('trial',i,c,g,p,q,u,excess,high,other)
        if p+excess<high or q+excess<other:return block(p,min(high,p+excess),min(other,q+excess),depth+1)
        if p==high:return False
        m=(high+p)//2
        return block(p,m,other,depth+1)and block(m+1,high,other,depth+1)
    for i,c,g,fives in windward.alternatives(B,X):
        discount,private=savings(n,h,i,gain(B)-g)
        c-=discount
        if not block(0,10000,10000):return False
    return True
@cache
def floor7(n):
    lo=-1;hi=500
    while lo+1<hi:
        mid=(lo+hi)//2
        if check(n,mid):lo=mid
        else:hi=mid
    return lo
if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    for n in map(int,[x for x in sys.argv if x.isdigit()]):
        tick=perf_counter()
        print('Cap',n,floor7(n),round(perf_counter()-tick,2),flush=True)
