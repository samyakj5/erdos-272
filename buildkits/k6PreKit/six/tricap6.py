from math import comb,gcd
from functools import cache
def supply(n):
    return comb(n,3)-(n-1)**2//4
@cache
def phi(n):
    return sum(gcd(n,i)==1 for i in range(1,n+1))
@cache
def slots(n,p,d,r):
    return tuple((p-x,y-p,phi((y-x)//d))
                 for x in range(r,p+1,d)for y in range(x+5*d,n,d)if p<=y)
@cache
def tares(n,p,w,m):
    ret=[]
    for r in range(m):
        price=0;grid=[]
        for d in range(2,(n-1)//5+1):
             if m%d:
                 price+=w*max(len(slots(n,p,d,v))for v in range(r%gcd(m,d),d,gcd(m,d)))
             else:
                 line=slots(n,p,d,r%d);price+=w*len(line)
                 grid.extend((i,j,min(w,u))for i,j,u in line)
        ret.append((price,tuple(grid)))
    return tuple(ret)
def shortpay(n,i):
    """Upper on 14S minus all private triples in short members, by Cumin mode."""
    if i in (41,51):return 14
    if i in (42,43):return min(14*(n+(3 if i==42 else -3)),11*n+73)
    if i in (52,54):return min(14*(n-(2 if i==52 else 4)),8*n+41)
    if i==53:return min(14*6,8*n+41)
    if i in (62,63,64,65):return 0
    raise ValueError('use one concrete mode')
