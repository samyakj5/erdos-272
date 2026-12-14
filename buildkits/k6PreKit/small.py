from itertools import combinations
from math import gcd
def ap(s):
    a=sorted(s)
    return bool(a) and len({j-i for i,j in zip(a,a[1:])})<=1

def miss(s):
    return sum(not set(range(i,k+1,gcd(j-i,k-i)))<=s for i,j,k in combinations(sorted(s),3))

