"""Exceptional full supports for a mixed price of 72 units."""
from plumshape import *
from gridpaper import audit
import sys
if not __debug__:raise RuntimeError
def one(X,t=5):
    n=len(X)
    D=prices(X)
    return min(3*private(X[a:n-b])+8*sum(min(t,n-D[i])for i in X if i<X[a] or i>X[n-b-1])
               for s in range(5)for a in range(s+1)for b in [s-a])
def extra(L):
    core=set(range(1,L+1))
    def valid(U):
        if len(U)!=L+2 or 0 in U or L+1 in U:return False
        return True
    for y in list(-a for a in range(1,L))+list(L+1+a for a in range(1,L))+[Fraction(2*a+1,2)for a in range(1,L)]:
        for i in core:
            for z in (2*i-y,2*y-i,(Fraction(i)+y)/2):
                X=core|{y,z}
                if valid(X):yield norm(X)
    # Two of 2u−v, 2v−u and (u+v)/2 are known.
    eq=((2,-1),(-1,2),(1,1))
    for (a,b),(c,d) in combinations(eq,2):
        for i in core:
            for j in core:
                if i==j:continue
                t=i*(a+b);w=j*(c+d);D=a*d-b*c
                u=Fraction(d*t-b*w,D);v=Fraction(a*w-c*t,D)
                X=core|{u,v}
                if valid(X):yield norm(X)
def support(Y):
    candidates=set()
    for a,b in combinations(sorted(Y),2):
        for i in range(1,5):
            d=Fraction(b-a,i)
            for j in range(5-i):
                R={a+(k-j)*d for k in range(5)}
                if len(Y&R)>=3:
                    candidates.update(z for z in R-Y if z<min(Y)or z>max(Y))
    return candidates
def lowY(s):
    if s==1:
        for p,F in audit(5,2,16):
            yield set(range(1,6))|set(F)
    if s==2:
        for y in list(-a for a in range(1,5))+[Fraction(2*a+1,2)for a in range(1,5)]:
            Y=set(range(1,6))|{y}
            if private(norm(Y))<=7:yield Y
def larger():
    for s in (1,2):
        for Y in lowY(s):
            for Z in combinations(sorted(support(Y)),s):
                U=Y|set(Z)
                # Reject progressions before calling norm.
                X=sorted(U)
                if all(X[i]+X[i+2]==2*X[i+1]for i in range(len(X)-2)):continue
                Q=norm(X)
                if max(prices(Q).values())>5:continue
                yield Q
def charges72():
    C={}
    def insert(Q,q):
        v=q-one(Q)
        if v>0:
            for H in (Q,tuple(Q[-1]-x for x in reversed(Q))):C[H]=max(C.get(H,0),v)
    for K in (8,9,10,11):
        for Q in supported(K-2):
            if max(prices(Q).values())<=K-2:insert(Q,72)
        if K<=9:
            for Q in set(extra(K-2)):
                if max(prices(Q).values())<=K-2:insert(Q,72)
    print('Two-label exceptions',len(C),flush=True)
    for Q in set(larger()):insert(Q,72)
    print('After larger-fringe exceptions',len(C),flush=True)
    for L in (7,8,9):
        for y in list(-a for a in range(1,L))+[Fraction(2*a+1,2)for a in range(1,L)]:
            insert(norm(tuple(range(1,L+1))+(y,)),40)
    print('After one-label exceptions',len(C),'span',max(P[-1]for P in C),flush=True)
    return C
if __name__=='__main__':
    C=charges72()
    if '--show' in sys.argv:print(sorted((v,P)for P,v in C.items())[-10:])
    R=pack(C);print('book',R,flush=True)
    print([(n,price(n,R))for n in (90,105,115)],flush=True)
