"""Reserve all one-label classes and use only the size-six core configuration."""
from maple import *
import cedar,oak as oak_module

@cache
def cutoffs(n,k,t):
    C=lambda v:star(n,t,v)
    terms=[]
    for x,y in ((5,5),(5,6),(6,6)):
        E=((k-x)**2+(k-y)**2)*C(1)
        terms.append(E+min(x*C(y)-y*comb(x,2),y*C(x)-x*comb(y,2)))
        if x==6:
            terms.extend(E+rawcover(n,k,k,k,t,u,x,y)for u in (1,2,3))
    terms.extend(z for j,r,z,_ in olddual(n,k,t)if j==4 or j==5 and r>0)
    return max(terms)
direct=cedar.improve
def guarded_improve(B,G,goal,level=2,limit=8,dbg=False):
    if B.H!=B.V or B.H!=8:return direct(B,G,goal,level,limit,dbg)
    X=Geometry(B,G,level)
    U=nr.inner_near(X,1)
    def combined(n,k,t):
        return [(0,0,cutoffs(n,k,t),(17*(cutoffs(n,k,2)-lantern.bounty(X))+2*extra(n)+27)//28),(8,8,INF,(17*mass(n)+7*U+extra(n)+13)//14)]
    saved=cedar.dual;cedar.dual=combined
    try:return direct(B,G,goal,level,limit,dbg)
    finally:cedar.dual=saved
cedar.improve=guarded_improve

@cache
def extra(n):
    # New fine-grid centers for two labels at core length 6, with 6d≥n.
    return sum(8*max(0,S.bnd(n,d//2)-2)+16
            for d in range(2,(n-1)//5+1,2) if 6*d>=n)

def audit():
    from audit48 import audit as active8
    from audit_prices import A,phi
    active8(5,3,31)
    assert sum(phi[i]*A(8,i)for i in range(4,8))+2*(A(8,3)-A(8,2)//2)>=31
    assert sum(phi[i]*A(8,i)for i in range(3,8))>=31
    H=table9()[0]
    for a in range(1,5):
        assert loss(6,-a,0)<=4
        for b in range(a,13):
            for z in (-b,7+b):
                if z==-a:continue
                need=31-36+sum(loss(6,-a,z))
                assert need<=min(4,H[a])+(min(4,H[b])if b<=5 else 0),(a,b,z,need)
    print('Size 8 joint rate 31 checked')
