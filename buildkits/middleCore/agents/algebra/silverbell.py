"""Short common cores hit by the central ordinary interval."""
from lilac import *
oldcrowd=walnut.short_limit
olddensefee=walnut.dense
def bound6(X,d):
    a=min(X.A,X.T);q=X.mid
    o=X.G.hi;z=X.G.hz
    if a<=q+d or (a-q)*(a-d)<=z:return INF
    return max(2*q+1,o+4+max(z//(a-q-d),z//(a-q)+z//(a-d)))
def shorter_limit(B,X):
    old=oldcrowd(B,X)
    n=B.N;a=min(X.A,X.T);q=X.mid;o=X.G.hi
    if o==0:return old
    if 3*((n-1)//4)>=n-o+1:return old
    d=(o-1)//2
    if a<=q+2*d:return old
    return min(old,max(16,n-a+9,2*q+1+bound6(X,d)))
def clipped_dense(B,t):
    old=olddensefee(B,t)
    if t!=2:return old
    assert B.K==B.H==B.V==8
    return min(old,ordered(B.N))
walnut.short_limit=shorter_limit
walnut.dense=clipped_dense
