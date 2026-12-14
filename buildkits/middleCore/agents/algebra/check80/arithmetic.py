"""Independent short-length and price arithmetic in the extension range."""
from lens import *
from lower import R, bound_regular,bound_short,regloss
from small_center import budget
from math import comb
from arc import points,erosion
from tariff import primegrid,shortcost,longcost
if not __debug__:raise RuntimeError('Enable assertions')
nchecks=0
for b in range(1,150):
    def slots(i):return min(i,b-i+1)if 3<=i<=b else 0
    assert S.m(b)==sum(map(slots,range(3,b+1)))
    for k in range(5,14):
        assert bound_regular(b,k)==shortcost(b,k)==sum(slots(i)for i in range(3,k))
        assert longcost(b,k)==sum(slots(i)for i in range(k,b+1))
        for j in range(1,k+2):
            F=sum(max(0,min(i-j,b-i+1))for i in range(3,min(b+1,k)))
            assert bound_short(b,k,j)==F,(b,k,j,F,bound_short(b,k,j))
            E=longcost(b,k)-sum(max(0,min(i-j+1,b-i+1))for i in range(k,b+1))
            assert erosion(b,k,j)==E
            if b>=k:assert E>=erosion(b-1,k,j)
            nchecks+=1
for n in range(80,120):
    def b(d):return (n-1)//d+1
    assert budget(n)==S.goal(n)+1
    m=sum(S.m(b(d))for d in range(1,(n-1)//2+1))
    assert S.M(n)==m
    assert R[n]==4*(budget(n)-m)-13
    for k in range(6,max(10,2*n//25)+1):
        full=sum(shortcost(b(d),k)for d in range(2,(n-1)//2+1))
        tot=max(sum(bound_short(b(d),k,g//d)for d in range(2,(n-1)//2+1)if g%d==0)for g in range(1,n))
        assert regloss(n,n,k)==full-tot
        B=Thin(n,n,k,k,k,k,False,1,False)
        assert gain(B)-k>=0 and 2*k+2<n
        for t in range(1,5):
            a=points(n,t)
            assert all(a[i]>=a[i-1]+k for i in range(1,len(a)))
            assert min(star(n,t,i+1)-star(n,t,i)for i in range(0,k))>=k
        nchecks+=1
    for k,q in ((8,32),(9,48),(10,63),(10,80),(11,80)):
        for d in S.P:
            assert primegrid(b(d),k,q,0)==S.gridfee(b(d),q,k,k)
            nchecks+=1
print('Range 80..119 checked',nchecks,'parameter combinations')
