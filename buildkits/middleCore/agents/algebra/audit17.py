"""Only the extra scalar checks for price 17 per unit at size nine."""
from itertools import combinations
from math import gcd
from sharper import loss
if not __debug__:raise RuntimeError
def singles(L):
    return min(sum(gcd(x,y)<=a for x,y in combinations(range(a+1,a+1+L),2))
               for a in range(1,L+1))
def doubles(L):
    return min((L*L-sum(loss(L,-a,z)),a,z)
               for a in range(1,L-1) for b in range(a,2*L+1)
               for z in (-b,L+1+b)if z!=-a)
if __name__=='__main__':
    s=singles(8);p=singles(7);r=doubles(7)
    print('Size 9 one label',s,'core 7 one label',p,'core 7 two labels',r)
    assert s>=19 and p>=14 and r[0]>=30
