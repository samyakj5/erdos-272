"""Check the short tariff at scale fourteen for measured length six."""
from math import gcd,comb
from itertools import combinations
from functools import cache
def ap(S):
    A=sorted(S)
    return len(S)<3 or all(2*y==x+z for x,y,z in zip(A,A[1:],A[2:]))
def cost(S):
    def bad(a,b,c):
        d=gcd(b-a,c-b)
        return (c-a)//d>=len(S) or any(u not in S for u in range(a+d,c,d))
    return 14-sum(bad(a,b,c)for a,b,c in combinations(sorted(S),3))
P=frozenset((-24,-12,-6,0,4,6,8,12,18,24,36))
E=({2*x-y for x in P for y in P}|{(x+y)//2 for x in P for y in P})-P
def test(k):
    r=14-comb(k-1,2)
    arms=P-{0,12}
    Y=[frozenset((0,12,*X))for h in range(k-2,4)for X in combinations(arms,h)]
    Y.sort(key=lambda X:-cost(X))
    val=[cost(X)for X in Y]
    near=[sum(1<<j for j,y in enumerate(Y) if i!=j and ap(x&y))for i,x in enumerate(Y)]
    @cache
    def clique(mask):
        u=mask;order=[];wt=0
        while u:
            live=u;wt+=val[(u&-u).bit_length()-1]
            while live:
                b=live&-live;i=b.bit_length()-1
                order.append((b,i,wt));u^=b;live=(live^b)&~near[i]
        best=0
        for b,i,w in reversed(order):
            if w<=best:break
            mask^=b;best=max(best,val[i]+clique(mask&near[i]))
        return best
    @cache
    def edge(A,x):
        return max([0]+[cost({0,12,*H,x})-r for h in range(k-3,3)for H in combinations(A-{0,12},h)])
    @cache
    def premium(g,L,R):
        D=frozenset(u for u in P if L<=u<=R and (g*u)%12==0)
        mask=sum(1<<i for i,y in enumerate(Y)if y<=D)
        correction=clique(mask)-len(D)*r
        correction+=sum(edge(D,x)for x in E if L<=x<=R and (g*x)%12==0)
        return correction
    ans=[]
    for n in range(31,54):
       h=max(premium(gcd(12,g),-(12*c//g),12*(n-1-c-g)//g+12)for c in range(n)for g in range(1,n-c))
       ans.append(h)
    print(k,r,ans,flush=True)
    return max(ans)
if __name__=='__main__':
    print([test(k)for k in (4,5)])
