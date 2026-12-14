"""For each unspanned triple, charge an uncovered pair at an end."""
from dock import *
import arm2_list
from itertools import combinations
def extend(Y,L):
    A=set(Y)
    for x,y in combinations(Y,2):
        d=y-x
        if all(x+i*d in A for i in range(2,L)):
            for z in (x-d,x+L*d):
                if z<Y[0] or z>Y[-1]:
                    yield tuple(a-min(z,Y[0])for a in sorted((*Y,z)))
def duplicates():
    for j in range(3):
        Y=set(range(5))|set(range(-2*j,9-2*j,2))
        yield tuple(sorted(y-min(Y)for y in Y))
@cache
def kinks():
    C={}
    for X,(f,v)in arm2_list.DATA.items():
        if len(X)==7:C[X]=(10 if f==1 else 16)-v
        elif f==1:
            for Y in extend(X,5):C[Y]=max(C.get(Y,0),6-v)
    for Y in duplicates():C[Y]=max(C.get(Y,0),4)
    return fabric2.pack(C)
@cache
def kink_sum(n):
    return fabric2.price(n,kinks())
@cache
def tip(B,G):
    w=B.N-G.lo;z=G.hz
    D=max(2,(w-1+G.ha)//2,1+isqrt(z))
    return ((D-2)*z+z*z//D)//2
def quayside(B,G,U,dbg=False):
    old=lifted(B,G,U,dbg)
    Q=tip(B,G);E=budgets(B,G)[1];fee=kink_sum(B.N)
    top=(Q+4*E+6*U+fee)//16
    if dbg:print('tip',Q,E,U,fee,top)
    return min(old,top)
bay.rowprice=quayside
