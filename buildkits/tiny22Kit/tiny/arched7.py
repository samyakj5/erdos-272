"""Check the individual price on any seven consecutive positions in the member."""
from itertools import combinations
from math import gcd

def checker(n):
    hull={(a,b,c):sum(1<<t for t in range(a,c+1,gcd(b-a,c-b)))
          for a,b,c in combinations(range(n),3)}
    tested=0
    worst=35
    for tail in combinations(range(1,n),6):
        X=(0,)+tail
        if all(x==i*X[1] for i,x in enumerate(X)):continue
        m=sum(1<<x for x in X)
        cost=sum(bool(hull[t]&~m) for t in combinations(X,3))
        if cost<8:raise AssertionError((X,cost))
        tested+=1
        worst=min(worst,cost)
    print('PASS at n',n,'crooked shapes',tested,'minimum',worst)

if __name__=='__main__':
    checker(24)
