from dart2 import loss
import low_short as l
import mosaic,tether,tether9
from math import isqrt
import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent.parent/'structure'))
import boostwide
def minU(n,h):
    b=l.lower(n,h) if (n//5*5+3)//(h-1)<=21 else 0
    if n>=120 and h>=9:b=max(b,boostwide.boost(n,h))
    return max(n-1,b)
def test(n,k,h,chat=False):
    assert 3<=k<h<=10
    q=l.goal(n)-l.M(n)+l.regloss(n,n,k)+loss(n,k,h)
    a=k-1
    R=h*(n-2)-h*(h-1)//2
    U=a*a*(n-2-a)
    T=R+U
    L=minU(n,h)
    X=l.Improved(n,n,k,k,h,h,True)
    for i in range(40):
        d=min(U+R-q-1,T-q-1,l.m(n))
        if chat:print('step',n,k,h,q,R,U,T,L,d)
        if d<0 or U<=L:return True
        old=U,T
        G=l.Geo(4*(d+3)+1).tighten(n,n)
        Y=l.Geometry(X,G,2)
        rho=mosaic.bonus(Y)
        joint=tether9.check(n,k,h,G.hi,G.hz)-loss(n,k,h)
        w=0
        for t in range(1,(h-2)//3+2):
            if t>1:
                z=Y.near(t-1)
                if t==2 and h>=6:z=min(z,l.one_label(n,h,d))
                w+=z
            cost=a*l.star(n,t,a)-a*a*(a+1)//2
            U=min(U,(cost+w)//t)
            T=min(T,R+(cost+w-rho)//t,R+U-joint)
            if chat:print('  ',rho,t,cost,w)
        if old==(U,T):return False
    return False
if __name__=='__main__':
    tasks=[tuple(map(int,x.split()[1:4])) for x in open('init.log') if x.startswith('row ')and x.split()[2]=='3' and x.rstrip().endswith(' 0')]
    for n,k,h in reversed(tasks):
        print('case',n,k,h,int(h>k and test(n,k,h)),flush=True)

