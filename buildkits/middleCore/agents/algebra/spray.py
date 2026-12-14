"""Additional private and fixed-pair charges on shorter members."""
from tidegate import *
@cache
def regular_short(n):
    return 1+max(sum(max(0,min(i-g//d,(n-1)//d+2-i))for d in range(2,g+1)if g%d==0 for i in range(3,7))for g in range(1,n))
@cache
def savings(n,h,i,r):
    # Entered in comparisons including the paid short members.
    if i<4:
        return 0,max(0,r-regular_short(n))
    e=3 if i==5 else smallmods(n,h)[2]-1
    b=max(0,r-e)
    return b,6*b
