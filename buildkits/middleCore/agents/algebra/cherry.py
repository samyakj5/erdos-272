"""Count only the unavoidable private labels in the missing-core payment."""
from silverbell import *
@cache
def compulsory(n,u,q):
    paid=n-2+trellis.direct(n,2,7)[1]-6
    return max((b if b<=2*q+1 else b+min(0,max(2,n-6-b+bud2.freefee(n,2,(n-1)//(b-1)))-paid)
                for b in range(9,u+1)),default=0)
def crowded2(B,X):
    n=B.N;a=min(X.A,X.T);q=X.mid;o=X.G.hi
    old=shorter_limit(B,X)
    if o==0 or 3*((n-1)//4)>=n-o+1:return old
    d=(o-1)//2
    if a<=q+2*d:return old
    return min(old,max(16,n-a+6,2*q+1+bound6(X,d)))
def joint(B,X,t,rho,s):
    old=six(B,X,t,rho,s)
    if t!=2:return old
    n=B.N
    p=compulsory(n,min(limit6(X),s),X.mid)
    fee=max(ordered(n)+p,ordered5(n)+s)-2*gain(B)+3
    if rho>0:fee-=rho+4
    return min(old,fee)
bud2.dense2=joint
walnut.short_limit=crowded2
