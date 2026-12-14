from compress import *
def one(X,t=5):
    n=len(X)
    D=prices(X)
    return min(4*private(X[a:n-b])+11*sum(min(t,n-D[i])for i in X if i<X[a] or i>X[n-b-1])
               for s in range(5)for a in range(s+1)for b in [s-a])
def charges():
    C=shapes()
    for k in (8,9,10):
        L=k-1
        for y in list(-a for a in range(1,L))+[Fraction(2*a+1,2)for a in range(1,L)]:
            P=norm(tuple(range(1,L+1))+(y,))
            cost=one(P)
            if cost>=55:continue
            for Q in [P,tuple(P[-1]-x for x in reversed(P))]:
                C[Q]=max(C.get(Q,0),55-cost)
    return C
if __name__=='__main__':
    D=charges()
    print(len(D))
    R=pack(D);print(R)
    print([(n,price(n,R))for n in (90,105,115)])
