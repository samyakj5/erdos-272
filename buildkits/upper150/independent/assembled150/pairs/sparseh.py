import sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parent))
from strong import *
from tworoot import triple,prices,extra as legacy_extra
def sparse(n,k,j,h):
    assert 150<=n<=MAX and 3<=k<j<=h<n-2
    q=Q[j] if j in Q else prices(j)[0]
    low=triple(1)[max(k,3)][1]
    J=goal(n)-M(n)-(n-2)
    rho=loss(n,q,k)
    R=comb(n-1,2)-comb(n-1-h,2)-(n-2)
    D=m(n)
    worst=-10**12
    while D>=0:
        pay=(extra if j in Q else legacy_extra)(n,j,D,q)
        B=budget(n,D)+pay-rho+(q-low)*R
        new=B//q-J-1
        worst=max(worst,new-D)
        if new>=D:break
        D=new
    return worst
if __name__=='__main__':
    for a,b,k,j in [(300,310,9,17),(311,320,11,17),(321,330,12,17),
                    (300,310,7,18),(311,320,8,18),(321,330,9,18),
                    (331,350,12,18),(337,350,4,19),(351,370,6,19),
                    (371,390,7,19),(391,400,9,19),(391,400,4,20)]:
        for n in range(a,b+1):
            assert sparse(n,k,j,j)<0,(n,k,j)
        print(a,b,k,j,'passed',flush=True)

