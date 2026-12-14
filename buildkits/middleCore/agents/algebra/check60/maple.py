"""A bound on k-members using pairs reused by many representatives."""
from oak import *
import cedar
from fractions import Fraction

@cache
def outside_pairs():
    # The complete 3-term completion template of the pair (0,2).
    T=set(map(Fraction,(-2,0,1,2,4)))
    extra=set()
    for x in T:
        for z in T-{x}:
            for y in (2*x-z,2*z-x,(x+z)/2):
                if y in T:continue
                P={x,y,2*x-y,2*y-x,(x+y)/2}
                if len(P&T)>=3:extra.add((x,y))
    assert len(extra)==4
    return tuple(sorted(extra))

@cache
def mass(n,k=8):
    assert k==8
    def light(m):
        if m<k:return 0
        d=(m-2)//(k-3)
        h=min(k,d)
        no=max(min(gram(m,k),k*k*h),49*h)
        if d<=k:return no
        return max(no,25*d,5*k*k+(10+len(outside_pairs()))*(d-k))
    return n+max(k*s+light(n-4*s)for s in range(n//4+1))

@cache
def branches(n,k,t):
    assert k==8 and 60<=n<=149
    terms=[]
    for x in (k-2,k-1):
        for y in range(x,k):
            E=((k-x)**2+(k-y)**2)*star(n,t,1)
            if x==k-2:
                terms.append(E+min(x*star(n,t,y)-y*comb(x,2),y*star(n,t,x)-x*comb(y,2)))
            for u in (1,2,3):
                terms.append(E+rawcover(n,k,k,k,t,u,x,y))
    terms.extend(z for j,r,z,_ in olddual(n,k,t)if 4<=j<=k-3)
    return [(0,0,max(terms),INF),(8,8,INF,2*mass(n))]
olddual=cedar.dual
cedar.dual=branches
if __name__=='__main__':
    print('outside',outside_pairs())
    print('limits',[(n,mass(n))for n in (80,90,100,110,120,121,125,130,135,140,149)])
