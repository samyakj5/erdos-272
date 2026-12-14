"""Price one-label rows in the uncovered-pair budget, with endpoint extensions."""
from breakwater import *
import arms
@cache
def endpoints():
    marks={}
    for d in range(1,118//4+1):
        for z in range(4*d-118,119):
            if z%d==0 and -d<=z<=5*d:continue
            if gcd(d,z)!=1:continue
            A=tuple(sorted([z,*range(0,5*d,d)]))
            f,q=arms.price(tuple(x-A[0]for x in A))
            assert f==1
            if q>=16:continue
            for v in (-d,5*d):
                X=tuple(sorted((*A,v)));X=tuple(x-X[0]for x in X)
                marks[X]=min(q,marks.get(X,q))
    return marks
@cache
def also(q,p,r):
    C={X:4*(w-v)for X,(f,v)in arm_list.DATA.items()if (w:=(r if f==1 else q))>v}
    for j in range(3):
        Y=set(range(5))|set(range(-2*j,9-2*j,2))
        X=tuple(sorted(y-min(Y)for y in Y))
        C[X]=max(C.get(X,0),4*(q-10)-2*p,4*q-4*p)
    for X,v in endpoints().items():
        if 4*r-p>4*v:C[X]=max(C.get(X,0),4*(r-v)-p)
    return fabric2.pack(C)
@cache
def extras(n,q,p,r):return fabric2.price(n,also(q,p,r))
def lifted(B,G,U,dbg=False):
    Q,T=budgets(B,G)
    best=both(B,G,U,dbg)
    for q,p,r in [(37,37,25),(35,35,24),(33,33,24),(32,30,22)]:
        assert r*4<=min(3*p,32+2*p,64+p)
        cost=4*Q+p*T+4*(q-r)*U+extras(B.N,q,p,r)
        top=cost//(4*q)
        if dbg:print('lift',Q,T,U,q,p,r,extras(B.N,q,p,r),top)
        best=min(best,top)
    return best
bay.rowprice=lifted
