"""Use the first and last exterior terms and apply threshold three also at k=7."""
from woodbine import *
from ranker import gram
from math import comb
import walnut
@cache
def listed7(n,a,q,o,z):
    C=fabric2.bag(7,9)
    assert all(Q[-1]>=7 for Q in C)
    b=tapestry.BOOK[7]
    def once(u,v):
        return sum(min(b[min(len(b)-1,(n-1)//g+1)],topiary.cost(n,g,a,q,u,v,z,C))for g in range(1,n//7+1))
    return max(once((o*(i+1))//4,o-(o*i)//4)for i in range(2))
def profile7(X):
    n=X.B.N;a=min(X.A,X.T);q=X.mid;G=X.G;o=G.hi;z=G.hz
    before=tapestry.fee(n,7)
    for args in ((43,12,5,600),(40,12,9,480),(37,14,12,490),(34,14,16,480),(30,15,21,510),(26,16,25,560)):
        A,Q,O,Z=args
        if a>=A and q<=Q and o<=O and z<=Z:
            return min(before,listed7(n,A,Q,O,Z))
    return before
prior7=stitch.price
def priced7(B,G,goal,level=2,limit=8,dbg=False):
    if B.K!=7 or B.branch!=1:return prior7(B,G,goal,level,limit,dbg)
    X=Geometry(B,G,level)
    v=profile7(X)
    saved=stitch.fee
    stitch.fee=lambda n,L:v if L==7 else saved(n,L)
    try:return prior7(B,G,goal,level,limit,dbg)
    finally:stitch.fee=saved
def limit7(B,X):
    value=crowded(B,X)
    a=min(X.A,X.T);q=X.mid;o=X.G.hi;z=X.G.hz
    if B.N-o+1<=3*(o-2) or a<2*(o-1) or a<=q+3*((o-1)//2):return value
    r=min((a-o+3)//2,(3*(a-q)-2*o+6)//5)
    if r<=0:return value
    return min(value,max(16,2*q+1,o+18,o+9+z//r))
beforepart=stitch.partial
beforemass=stitch.mass2
@cache
def part7(n,k,h,t):
    orig=beforepart(n,k,h,t)
    if k!=h or k!=7:return orig
    C=lambda r:inside(n,t,r)
    return max(orig,C(7)+2*C(6)-18+4*C(4)-72,2*C(7)-7+C(5)-10+4*C(4)-72)
@cache
def mass7(n,k,h):
    orig=beforemass(n,k,h)
    if k!=h or k!=7:return orig
    return min(orig,max(7*s+gram(n-3*s,7)for s in range(n//3+1)))
stitch.price=priced7
stitch.partial=part7
stitch.mass2=mass7
walnut.short_limit=limit7
