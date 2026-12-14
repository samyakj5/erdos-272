"""An independent exact fixed-pair fee check for the weight two truncation."""
from functools import lru_cache
from math import gcd

@lru_cache(None)
def divisors(g):
    return tuple(i for i in range(2,g+1) if g%i==0)

def fee(n,g):
    # ideals over the divisor poset, including 1
    ideals = [frozenset([1])]
    for u in divisors(g):
        ideals += [S|{u} for S in ideals if S.issuperset(divisors(u)[:-1])]
    def bill(S):
        holes = sum(u not in S and S.issuperset(divisors(u)[:-1])
                    and sum(len(divisors(p))==1 for p in divisors(u))>=2
                    for u in divisors(g))
        debit = sum(sum(gcd(i,j)==1 for i in range(1,j)) for j in S if j>1)
        score = 2*holes - debit
        for j in S:
            nu = sum(j*p in S and len(divisors(p))==1 for p in divisors(g//j))
            if nu:
                z = min(4,(n-1-g)*j//g)
                # F_j(0),F_j(1),F_j(2)
                f = (0,1,1+j%2)
                score += nu*z-min(f[a]+f[z-a] for a in range(3) if 0<=z-a<=2)
        return score
    return max(map(bill,ideals))

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Requires assertions')
    costs = [fee(299,g) for g in range(1,299)]
    print('Max J_2 on 299',max(costs),'at gaps',[i for i,x in enumerate(costs,1) if x==max(costs)])
    print('Max doubled-list top three sum',sum(sorted(costs*2,reverse=True)[:3]))
    assert max(costs)==7
